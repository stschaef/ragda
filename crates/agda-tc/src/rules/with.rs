//! `Agda.TypeChecking.With`: with-abstraction.
//!
//! `f ps with e` is elaborated by *generating a second function* — the
//! with-function — whose type is the parent's right-hand-side type with `e`
//! abstracted out, and whose clauses are the user's with-clauses with the
//! parent's patterns factored through.  The parent's body becomes a call to
//! it.  Upstream splits the work between `TypeChecking/With.hs` (this module)
//! and `Rules/Def.hs`'s `checkWithRHS` / `checkWithFunction` (which live in
//! [`crate::rules::def`], at upstream's own call sites).
//!
//! # The soundness question, and where it is answered
//!
//! A with-clause's left-hand side is *not* checked against the with-function's
//! type directly: the user writes it in terms of the **parent's** patterns, and
//! [`strip_with_clause_patterns`] is what verifies that the two agree and
//! rewrites the former into the latter.  Get it wrong and a clause claims to
//! cover a case it does not — a wrong accept of the worst kind — so every
//! shape this port cannot factor is [`TCErr::NotImplemented`] rather than a
//! guess.  The mismatch verdict itself is upstream's
//! [`TypeError::WithClausePatternMismatch`], exit 42.
//!
//! The second half of the answer is that nothing is special-cased downstream:
//! the with-function is an ordinary `Defn::Function` in the parent's mutual
//! block, so `Coverage.hs` runs on it (a `with` that drops a case is
//! `[CoverageIssue]`, not a silent total function) and `TermCheck` sees the
//! parent → with-function → parent call cycle.
//!
//! # What is implemented, and what refuses
//!
//! | upstream | here |
//! |---|---|
//! | `splitTelForWith`, `splitTelescope` | [`split_tel_for_with`], [`split_telescope`] |
//! | `withFunctionType`, `piAbstract` (`OtherType`) | [`with_function_type`] |
//! | `withArguments` | [`with_arguments`] |
//! | `buildWithFunction` | [`build_with_function`] |
//! | `stripWithClausePatterns` | [`strip_with_clause_patterns`] |
//! | `withDisplayForm` | **not ported**: display forms are printing only |
//! | `piAbstract` for `IdiomType` (`with … in eq`) | [`pi_abstract_idiom`] |
//! | `piAbstract` for `EqualityType` (`rewrite`) | [`pi_abstract_equality`] |
//! | `telePiPath_`'s boundary (cubical `IApplyP`) | [`tele_pi_path_`] |
//! | `abstractTerm`, typed for a constructor with-expression (#745) | [`abstract_term`] |
//!
//! ## `abstractTerm`: typed for constructors, as upstream
//!
//! Upstream abstracts a with-expression that is a *constructor application*
//! through `checkInternal`, replacing an occurrence only where the types
//! match; every other with-expression is abstracted structurally by `absTerm`.
//! [`abstract_term`] does the same, with a temporary `hole` axiom and
//! [`crate::check_internal::Action::Abstract`] as the pre-action.  Until it
//! was ported this module abstracted constructors structurally too, which
//! over-rejected `test/Succeed/Issue745b` once `normalise` went under Π.
//!
//! # Deviation from the Haskell original: no display form
//!
//! `withDisplayForm` builds a `DisplayForm` that makes `aux a b c` print as
//! `f (suc a) (suc b) | c`.  `defDisplay` is read only by the pretty-printer,
//! which this port does not have, so it is not built.  The observable
//! consequence is confined to the *prose* of an error message mentioning a
//! with-function; `scripts/score.sh` compares error **names**.

use std::collections::BTreeSet;

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::{self, unnamed, visible, Arg, ArgInfo, NamedArg};
use agda_utils::Permutation;

use crate::monad::base::{Tc, TCErr, TypeError, TCM};
use crate::monad::builtin::EqualityView;
use crate::monad::state::Defn;
use crate::substitute::{
    apply_subst_dom, apply_subst_term,
    apply_subst_type, raise, raise_s,
};
use crate::syntax_internal::{
    Abs, AbsKind, DeBruijnPattern, DomId, Elim, Level, LevelId, Pattern,
    PlusLevel, QNameId, Sort, SortId, Tele, Telescope, Term, TermId, Terms, Tier, Type,
};

/* -------------------------------------------------------------------------- */
/* EqualSy: syntactic equality for the sake of with-abstraction               */
/* -------------------------------------------------------------------------- */

/// `EqualSy Term` (`TypeChecking/Abstract.hs:318`).
///
/// Ignores `ConInfo`, `Origin`, cached free variables, the `Abs` binder name,
/// sorts inside a [`Type`], and the *content* of a `DontCare` ("irrelevant
/// things are syntactically equal").
///
/// # Why this is not `==` on [`TermId`]
///
/// The persistent tier is hash-consed, so there id equality *is* structural
/// equality — but with-abstraction runs on the **scratch** tier, which is
/// deliberately not interned, so two structurally identical scratch terms are
/// two different ids.  Id equality is still the fast path and is checked
/// first; it can only be right.
pub fn equal_sy(terms: &Terms, u: TermId, v: TermId) -> bool {
    if u == v {
        return true;
    }
    match (terms.term(u), terms.term(v)) {
        (Term::Var(i, _), Term::Var(j, _)) => i == j && equal_sy_spines(terms, u, v),
        // `Eq ConHead` is `(==) `on` conName`, and `Eq QName` ignores the
        // occurrence's spelling, which a `ConHeadId` carries (t307).
        (Term::Con(c, _, _), Term::Con(d, _, _)) => {
            (c == d || terms.con_head(c).name == terms.con_head(d).name) && equal_sy_spines(terms, u, v)
        }
        (Term::Def(f, _), Term::Def(g, _)) => f == g && equal_sy_spines(terms, u, v),
        (Term::MetaV(x, _), Term::MetaV(y, _)) => x == y && equal_sy_spines(terms, u, v),
        // Literal ids are not interned on the scratch tier, so compare the literals.
        (Term::Lit(a), Term::Lit(b)) => a == b || terms.literal(a) == terms.literal(b),
        (Term::Lam(ai, b), Term::Lam(bi, c)) => {
            equal_sy_arg_info(terms, ai, bi) && equal_sy_abs_term(terms, b, c)
        }
        (Term::Level(a), Term::Level(b)) => equal_sy_level(terms, a, b),
        (Term::Sort(a), Term::Sort(b)) => equal_sy_sort(terms, a, b),
        (Term::Pi(d, b), Term::Pi(e, c)) => {
            equal_sy_dom(terms, d, e) && equal_sy_abs_ty(terms, b, c)
        }
        // "Irrelevant things are syntactically equal."
        (Term::DontCare(_), Term::DontCare(_)) => true,
        _ => false,
    }
}

/// The `Abs a` instance: ignores `absName`, and compares the bodies under
/// whichever binder shape each side has.
///
/// Upstream's fall-through is `equalSy (absBody a) (absBody a')`, which
/// *raises* the `NoAbs` side into the binder.  The port's `NoAbs` body also
/// lives in the outer context, so the same raise is needed here.
fn equal_sy_abs_term(terms: &Terms, a: Abs<TermId>, b: Abs<TermId>) -> bool {
    match (a.kind, b.kind) {
        (AbsKind::Abs, AbsKind::Abs) | (AbsKind::NoAbs, AbsKind::NoAbs) => {
            equal_sy(terms, a.body, b.body)
        }
        // One side is `NoAbs`: upstream's `absBody` raises it by one, which we
        // cannot do without `&mut Terms`.  Answering "not equal" is the
        // conservative direction — see the module header on over-abstraction.
        _ => false,
    }
}

fn equal_sy_abs_ty(terms: &Terms, a: Abs<Type>, b: Abs<Type>) -> bool {
    match (a.kind, b.kind) {
        (AbsKind::Abs, AbsKind::Abs) | (AbsKind::NoAbs, AbsKind::NoAbs) => {
            equal_sy_ty(terms, a.body, b.body)
        }
        _ => false,
    }
}

/// `EqualSy Type`: "ignores sorts".
pub(crate) fn equal_sy_ty(terms: &Terms, a: Type, b: Type) -> bool {
    equal_sy(terms, a.term, b.term)
}

/// `EqualSy ArgInfo`: "ignore origin and free variables".
fn equal_sy_arg_info(
    terms: &Terms,
    a: crate::syntax_internal::ArgInfoId,
    b: crate::syntax_internal::ArgInfoId,
) -> bool {
    if a == b {
        return true;
    }
    let x = terms.arg_info(a);
    let y = terms.arg_info(b);
    x.hiding == y.hiding && x.modality == y.modality
}

/// `EqualSy (Dom a)`: "ignore the tactic and rewrite".
pub(crate) fn equal_sy_dom(terms: &Terms, a: DomId, b: DomId) -> bool {
    if a == b {
        return true;
    }
    let x = *terms.dom(a);
    let y = *terms.dom(b);
    x.name == y.name
        && x.is_finite == y.is_finite
        && equal_sy_arg_info(terms, x.info, y.info)
        && equal_sy(terms, x.value, y.value)
}

/// `EqualSy (Elim' a)`, with the `Arg` instance folded in: "ignores irrelevant
/// arguments and modality" — only the hiding has to agree, and an irrelevant
/// argument on either side matches anything (Agda issue #2775).
fn equal_sy_elim(terms: &Terms, a: Elim, b: Elim) -> bool {
    match (a, b) {
        (Elim::Proj(_, f), Elim::Proj(_, g)) => f == g,
        (Elim::Apply(ai, u), Elim::Apply(bi, v)) => {
            let x = terms.arg_info(ai);
            let y = terms.arg_info(bi);
            x.hiding == y.hiding
                && (!matches!(x.modality.relevance, common::Relevance::Relevant(_))
                    || !matches!(y.modality.relevance, common::Relevance::Relevant(_))
                    || equal_sy(terms, u, v))
        }
        (Elim::IApply(u, v, r), Elim::IApply(u2, v2, r2)) => {
            equal_sy(terms, u, u2) && equal_sy(terms, v, v2) && equal_sy(terms, r, r2)
        }
        _ => false,
    }
}

fn equal_sy_spines(terms: &Terms, u: TermId, v: TermId) -> bool {
    let a = terms.spine(u);
    let b = terms.spine(v);
    if a.len() != b.len() {
        return false;
    }
    // The slices borrow `terms`; copy the pairs out first.
    let pairs: Vec<(Elim, Elim)> = a.iter().copied().zip(b.iter().copied()).collect();
    pairs.into_iter().all(|(x, y)| equal_sy_elim(terms, x, y))
}

fn equal_sy_level(terms: &Terms, a: LevelId, b: LevelId) -> bool {
    if a == b {
        return true;
    }
    let Level { constant: m, plus: ps } = terms.level(a);
    let Level { constant: n, plus: qs } = terms.level(b);
    if m != n {
        return false;
    }
    let xs: Vec<PlusLevel> = terms.plus(Tier::of(a.raw()), ps).to_vec();
    let ys: Vec<PlusLevel> = terms.plus(Tier::of(b.raw()), qs).to_vec();
    xs.len() == ys.len()
        && xs
            .into_iter()
            .zip(ys)
            .all(|(x, y)| x.n == y.n && equal_sy(terms, x.atom, y.atom))
}

pub(crate) fn equal_sy_sort(terms: &Terms, a: SortId, b: SortId) -> bool {
    if a == b {
        return true;
    }
    match (terms.sort(a), terms.sort(b)) {
        (Sort::Univ(u, l), Sort::Univ(v, k)) => u == v && equal_sy_level(terms, l, k),
        (Sort::Inf(u, m), Sort::Inf(v, n)) => u == v && m == n,
        (Sort::SizeUniv, Sort::SizeUniv)
        | (Sort::LockUniv, Sort::LockUniv)
        | (Sort::LevelUniv, Sort::LevelUniv)
        | (Sort::IntervalUniv, Sort::IntervalUniv) => true,
        (Sort::PiSort(d, s, b1), Sort::PiSort(e, t, b2)) => {
            equal_sy_dom(terms, d, e)
                && equal_sy_sort(terms, s, t)
                && match (b1.kind, b2.kind) {
                    (AbsKind::Abs, AbsKind::Abs) | (AbsKind::NoAbs, AbsKind::NoAbs) => {
                        equal_sy_sort(terms, b1.body, b2.body)
                    }
                    _ => false,
                }
        }
        (Sort::FunSort(s1, s2), Sort::FunSort(t1, t2)) => {
            equal_sy_sort(terms, s1, t1) && equal_sy_sort(terms, s2, t2)
        }
        (Sort::UnivSort(s), Sort::UnivSort(t)) => equal_sy_sort(terms, s, t),
        (Sort::MetaS(x, _), Sort::MetaS(y, _)) => x == y && equal_sy_sort_spines(terms, a, b),
        (Sort::DefS(d, _), Sort::DefS(e, _)) => d == e && equal_sy_sort_spines(terms, a, b),
        _ => false,
    }
}

fn equal_sy_sort_spines(terms: &Terms, a: SortId, b: SortId) -> bool {
    let xs = terms.sort_spine(a).to_vec();
    let ys = terms.sort_spine(b).to_vec();
    xs.len() == ys.len()
        && xs
            .into_iter()
            .zip(ys)
            .all(|(x, y)| equal_sy_elim(terms, x, y))
}

/* -------------------------------------------------------------------------- */
/* isPrefixOf and absTerm                                                     */
/* -------------------------------------------------------------------------- */

/// `IsPrefixOf Term`: `is_prefix_of u v = Just es` when `v == u `applyE` es`.
fn is_prefix_of(terms: &mut Terms, u: TermId, v: TermId) -> Option<Vec<Elim>> {
    // An `&Terms` walk below: force what it can reach first (no-ops in
    // eager mode).
    terms.force_deep(u);
    terms.force_deep(v);
    is_prefix_of_forced(terms, u, v)
}

fn is_prefix_of_forced(terms: &Terms, u: TermId, v: TermId) -> Option<Vec<Elim>> {
    let heads_match = match (terms.term(u), terms.term(v)) {
        (Term::Var(i, _), Term::Var(j, _)) => i == j,
        (Term::Def(f, _), Term::Def(g, _)) => f == g,
        (Term::Con(c, _, _), Term::Con(d, _, _)) => c == d || terms.con_head(c).name == terms.con_head(d).name,
        (Term::MetaV(x, _), Term::MetaV(y, _)) => x == y,
        _ => false,
    };
    if heads_match {
        let us: Vec<Elim> = terms.spine(u).to_vec();
        let vs: Vec<Elim> = terms.spine(v).to_vec();
        if vs.len() < us.len() {
            return None;
        }
        let (vs1, vs2) = vs.split_at(us.len());
        if us
            .iter()
            .zip(vs1.iter())
            .all(|(x, y)| equal_sy_elim(terms, *x, *y))
        {
            return Some(vs2.to_vec());
        }
        return None;
    }
    if equal_sy(terms, u, v) {
        return Some(Vec::new());
    }
    None
}

/// `absTerm j u v` (`TypeChecking/Abstract.hs:387`): replace every occurrence
/// of `u` in `v` by de Bruijn variable `j`, shifting the variables at and above
/// `j` up by one.
///
/// `subst j u . absTerm j u == id`, which is what makes the with-function's
/// type instantiate back to the parent's when the with-argument is supplied.
///
/// Recursive, like [`crate::substitute::apply_subst_term`], which it mirrors
/// node for node.
pub fn abs_term(terms: &mut Terms, j: u32, u: TermId, v: TermId) -> TermId {
    if let Some(es) = is_prefix_of(terms, u, v) {
        let es: Vec<Elim> = es.into_iter().map(|e| abs_elim(terms, j, u, e)).collect();
        return terms.var(Tier::Scratch, j, &es);
    }
    match terms.view(v) {
        Term::Var(i, _) => {
            let es = abs_spine(terms, j, u, v);
            terms.var(Tier::Scratch, if i < j { i } else { i + 1 }, &es)
        }
        Term::Lam(info, b) => {
            let b = abs_abs_term(terms, j, u, b);
            terms.lam(Tier::Scratch, info, b)
        }
        Term::Lit(_) => v,
        Term::Def(f, _) => {
            let es = abs_spine(terms, j, u, v);
            terms.def(Tier::Scratch, f, &es)
        }
        Term::Con(c, ci, _) => {
            let es = abs_spine(terms, j, u, v);
            terms.con(Tier::Scratch, c, ci, &es)
        }
        Term::Pi(d, cod) => {
            let d = abs_dom(terms, j, u, d);
            let cod = abs_abs_ty(terms, j, u, cod);
            terms.pi(Tier::Scratch, d, cod)
        }
        Term::Sort(s) => {
            let s = abs_sort(terms, j, u, s);
            terms.sort_term(Tier::Scratch, s)
        }
        Term::Level(l) => {
            let l = abs_level(terms, j, u, l);
            terms.level_term(Tier::Scratch, l)
        }
        Term::MetaV(m, _) => {
            let es = abs_spine(terms, j, u, v);
            terms.meta_v(Tier::Scratch, m, &es)
        }
        Term::DontCare(w) => {
            let w = abs_term(terms, j, u, w);
            terms.dont_care(Tier::Scratch, w)
        }
        Term::Dummy(k, _) => {
            let es = abs_spine(terms, j, u, v);
            match k {
                crate::syntax_internal::DummyKind::DummyNamed(s) => {
                    terms.dummy(Tier::Scratch, s, &es)
                }
                crate::syntax_internal::DummyKind::DummyBrave(w) => {
                    let w = abs_term(terms, j, u, w);
                    terms.dummy_brave(Tier::Scratch, w, &es)
                }
            }
        }
    }
}

/// `absTerm` on a [`Type`].
pub fn abs_type(terms: &mut Terms, j: u32, u: TermId, t: Type) -> Type {
    Type {
        sort: abs_sort(terms, j, u, t.sort),
        term: abs_term(terms, j, u, t.term),
    }
}

fn abs_spine(terms: &mut Terms, j: u32, u: TermId, v: TermId) -> Vec<Elim> {
    let es: Vec<Elim> = terms.spine(v).to_vec();
    es.into_iter().map(|e| abs_elim(terms, j, u, e)).collect()
}

fn abs_elim(terms: &mut Terms, j: u32, u: TermId, e: Elim) -> Elim {
    match e {
        Elim::Apply(i, w) => Elim::Apply(i, abs_term(terms, j, u, w)),
        Elim::Proj(o, f) => Elim::Proj(o, f),
        Elim::IApply(x, y, r) => Elim::IApply(
            abs_term(terms, j, u, x),
            abs_term(terms, j, u, y),
            abs_term(terms, j, u, r),
        ),
    }
}

/// `absTerm j u (Abs x v) = Abs x (absTerm (j+1) (raise 1 u) v)`, and the
/// identity on `NoAbs` (whose body lives in the outer context).
fn abs_abs_term(terms: &mut Terms, j: u32, u: TermId, b: Abs<TermId>) -> Abs<TermId> {
    let (j, u) = under(terms, j, u, b.kind);
    Abs {
        name: b.name,
        kind: b.kind,
        body: abs_term(terms, j, u, b.body),
    }
}

fn abs_abs_ty(terms: &mut Terms, j: u32, u: TermId, b: Abs<Type>) -> Abs<Type> {
    let (j, u) = under(terms, j, u, b.kind);
    Abs {
        name: b.name,
        kind: b.kind,
        body: abs_type(terms, j, u, b.body),
    }
}

fn abs_abs_sort(terms: &mut Terms, j: u32, u: TermId, b: Abs<SortId>) -> Abs<SortId> {
    let (j, u) = under(terms, j, u, b.kind);
    Abs {
        name: b.name,
        kind: b.kind,
        body: abs_sort(terms, j, u, b.body),
    }
}

fn under(terms: &mut Terms, j: u32, u: TermId, kind: AbsKind) -> (u32, TermId) {
    match kind {
        AbsKind::Abs => (j + 1, raise(terms, Tier::Scratch, 1, u)),
        AbsKind::NoAbs => (j, u),
    }
}

fn abs_dom(terms: &mut Terms, j: u32, u: TermId, d: DomId) -> DomId {
    let dom = *terms.dom(d);
    let value = abs_term(terms, j, u, dom.value);
    let sort = dom.sort.map(|s| abs_sort(terms, j, u, s));
    let tactic = dom.tactic.map(|t| abs_term(terms, j, u, t));
    terms.alloc_dom(
        Tier::Scratch,
        crate::syntax_internal::Dom {
            value,
            sort,
            tactic,
            ..dom
        },
    )
}

fn abs_level(terms: &mut Terms, j: u32, u: TermId, l: LevelId) -> LevelId {
    let Level { constant, plus } = terms.level(l);
    let ps: Vec<PlusLevel> = terms.plus(Tier::of(l.raw()), plus).to_vec();
    let ps: Vec<PlusLevel> = ps
        .into_iter()
        .map(|p| PlusLevel {
            n: p.n,
            atom: abs_term(terms, j, u, p.atom),
        })
        .collect();
    terms.max_level(Tier::Scratch, constant, &ps)
}

fn abs_sort(terms: &mut Terms, j: u32, u: TermId, s: SortId) -> SortId {
    match terms.view_sort(s) {
        Sort::Univ(uv, l) => {
            let l = abs_level(terms, j, u, l);
            terms.univ_sort(Tier::Scratch, uv, l)
        }
        Sort::Inf(..)
        | Sort::SizeUniv
        | Sort::LockUniv
        | Sort::LevelUniv
        | Sort::IntervalUniv
        | Sort::DummyS(_) => s,
        Sort::PiSort(d, s1, s2) => {
            let d = abs_dom(terms, j, u, d);
            let s1 = abs_sort(terms, j, u, s1);
            let s2 = abs_abs_sort(terms, j, u, s2);
            terms.pi_sort(Tier::Scratch, d, s1, s2)
        }
        Sort::FunSort(s1, s2) => {
            let s1 = abs_sort(terms, j, u, s1);
            let s2 = abs_sort(terms, j, u, s2);
            terms.fun_sort(Tier::Scratch, s1, s2)
        }
        Sort::UnivSort(s1) => {
            let s1 = abs_sort(terms, j, u, s1);
            terms.univ_sort_of(Tier::Scratch, s1)
        }
        Sort::MetaS(m, es) => {
            let es: Vec<Elim> = terms.elims(Tier::of(s.raw()), es).to_vec();
            let es: Vec<Elim> = es.into_iter().map(|e| abs_elim(terms, j, u, e)).collect();
            terms.meta_s(Tier::Scratch, m, &es)
        }
        Sort::DefS(d, es) => {
            let es: Vec<Elim> = terms.elims(Tier::of(s.raw()), es).to_vec();
            let es: Vec<Elim> = es.into_iter().map(|e| abs_elim(terms, j, u, e)).collect();
            terms.def_s(Tier::Scratch, d, &es)
        }
    }
}

/* -------------------------------------------------------------------------- */
/* splitTelescope / splitTelForWith                                           */
/* -------------------------------------------------------------------------- */

/// `SplitTel` (`TypeChecking/Telescope.hs:267`): a telescope split in two,
/// plus the permutation of de Bruijn *levels* that takes the original to
/// `first ++ second`.
pub struct SplitTel {
    pub first: Telescope,
    pub second: Telescope,
    pub perm: Permutation,
}

/// `splitTelescope fv tel` (`TypeChecking/Telescope.hs:283`): the part of `tel`
/// that defines the variables `fv`, and the part that does not.
pub fn split_telescope(terms: &mut Terms, fv: &BTreeSet<u32>, tel: &Telescope) -> SplitTel {
    let n = tel.len();
    let is = crate::telescope::var_dependencies(terms, tel, fv);

    // `Perm n $ map (n-1-) $ VarSet.toDescList is ++ VarSet.toDescList isC`:
    // de Bruijn *index* `i` is telescope position `n - 1 - i`, and both lists
    // are in descending index order, i.e. ascending position order.
    let mut picks: Vec<usize> = Vec::with_capacity(n);
    for i in is.iter().rev() {
        picks.push(n - 1 - *i as usize);
    }
    for i in (0..n as u32).rev() {
        if !is.contains(&i) {
            picks.push(n - 1 - i as usize);
        }
    }
    let perm = Permutation::new(n, picks);

    let ts0 = crate::telescope::flatten_tel(terms, Tier::Scratch, tel);
    let names: Vec<agda_utils::Symbol> = tel.entries.iter().map(|e| e.name).collect();
    let rho = crate::telescope::renaming(terms, &perm.reverse());
    let ts1: Vec<DomId> = perm
        .permute(&ts0)
        .into_iter()
        .map(|d| apply_subst_dom(terms, Tier::Scratch, rho, d))
        .collect();
    let tel2 = crate::telescope::unflatten_tel(terms, Tier::Scratch, &perm.permute(&names), &ts1);

    let m = is.len();
    let first = Tele {
        entries: tel2.entries[..m].to_vec(),
    };
    let second = Tele {
        entries: tel2.entries[m..].to_vec(),
    };
    SplitTel {
        first,
        second,
        perm,
    }
}

/// The free variables of the with-expressions *and their types*
/// (`freeVarSet vtys`).
fn free_var_set_vtys(terms: &mut Terms, vtys: &[Arg<(TermId, EqualityView)>]) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    for vt in vtys {
        for (i, _) in crate::free::free_var_map(terms, &vt.thing.0).iter() {
            out.insert(*i);
        }
        for t in equality_view_free_terms(&vt.thing.1) {
            for (i, _) in crate::free::free_var_map(terms, &t).iter() {
                out.insert(*i);
            }
        }
        for s in equality_view_free_sorts(&vt.thing.1) {
            for (i, _) in crate::free::free_var_map(terms, &s).iter() {
                out.insert(*i);
            }
        }
    }
    out
}

/// Every [`TermId`] an [`EqualityView`] is built from, for the free-variable
/// traversal.
///
/// This is upstream's `instance Free EqualityView`
/// (`TypeChecking/Free/Generic.hs:285`):
///
/// ```haskell
/// OtherType t                   -> freeVars t
/// IdiomType t                   -> freeVars t
/// EqualityType _r s _eq l t a b -> freeVars (s, l, (t, a, b))
/// ```
///
/// The `EqualityType` arm is **not** optional bookkeeping: `splitTelForWith`
/// decides which entries of Δ go into Δ₁ from exactly this set, so a
/// `rewrite` whose equation mentions a pattern variable would otherwise be
/// abstracted in a telescope that does not bind it.
fn equality_view_free_terms(e: &EqualityView) -> Vec<TermId> {
    match e {
        EqualityView::OtherType(t) | EqualityView::IdiomType(t) => vec![t.term],
        EqualityView::EqualityType(d) => {
            let mut out = Vec::with_capacity(d.params.len() + 3);
            out.extend(d.params.iter().map(|(_, t)| *t));
            out.push(d.ty.1);
            out.push(d.lhs.1);
            out.push(d.rhs.1);
            out
        }
    }
}

/// The [`SortId`]s an [`EqualityView`] is built from; the other half of
/// [`equality_view_free_terms`].
fn equality_view_free_sorts(e: &EqualityView) -> Vec<SortId> {
    match e {
        EqualityView::OtherType(t) | EqualityView::IdiomType(t) => vec![t.sort],
        EqualityView::EqualityType(d) => vec![d.sort],
    }
}

fn apply_subst_vtys(
    terms: &mut Terms,
    rho: crate::syntax_internal::SubstId,
    vtys: &[Arg<(TermId, EqualityView)>],
) -> Vec<Arg<(TermId, EqualityView)>> {
    vtys.iter()
        .map(|vt| {
            let v = apply_subst_term(terms, Tier::Scratch, rho, vt.thing.0);
            let e = match &vt.thing.1 {
                EqualityView::OtherType(t) => {
                    EqualityView::OtherType(apply_subst_type(terms, Tier::Scratch, rho, *t))
                }
                EqualityView::IdiomType(t) => {
                    EqualityView::IdiomType(apply_subst_type(terms, Tier::Scratch, rho, *t))
                }
                // `instance Subst EqualityTypeData`: everything but the range
                // and the name of `_≡_` travels.  Leaving this as the identity
                // — as it was while `rewrite` was refused — would silently keep
                // a parent-context term inside a with-function's type.
                EqualityView::EqualityType(d) => {
                    EqualityView::EqualityType(Box::new(apply_subst_eqt(terms, rho, d)))
                }
            };
            Arg::new(vt.info.clone(), (v, e))
        })
        .collect()
}

/// `applySubst` on an [`EqualityTypeData`]
/// (`TypeChecking/Substitute.hs:1316`).
fn apply_subst_eqt(
    terms: &mut Terms,
    rho: crate::syntax_internal::SubstId,
    d: &crate::monad::builtin::EqualityTypeData,
) -> crate::monad::builtin::EqualityTypeData {
    let sort = crate::substitute::apply_subst_sort(terms, Tier::Scratch, rho, d.sort);
    let params = d
        .params
        .iter()
        .map(|(i, t)| (*i, apply_subst_term(terms, Tier::Scratch, rho, *t)))
        .collect();
    let ty = (d.ty.0, apply_subst_term(terms, Tier::Scratch, rho, d.ty.1));
    let lhs = (d.lhs.0, apply_subst_term(terms, Tier::Scratch, rho, d.lhs.1));
    let rhs = (d.rhs.0, apply_subst_term(terms, Tier::Scratch, rho, d.rhs.1));
    crate::monad::builtin::EqualityTypeData {
        range: d.range,
        sort,
        name: d.name,
        params,
        ty,
        lhs,
        rhs,
    }
}

/// `splitTelForWith` (`TypeChecking/With.hs:101`).
///
/// Returns `(Δ₁, Δ₂, π, Δ₁Δ₂ ⊢ t', Δ₁ ⊢ vtys')`.
#[allow(clippy::type_complexity)]
pub fn split_tel_for_with(
    terms: &mut Terms,
    delta: &Telescope,
    t: Type,
    vtys: &[Arg<(TermId, EqualityView)>],
) -> (
    Telescope,
    Telescope,
    Permutation,
    Type,
    Vec<Arg<(TermId, EqualityView)>>,
) {
    let fv = free_var_set_vtys(terms, vtys);
    let SplitTel {
        first: delta1,
        second: delta2,
        perm,
    } = split_telescope(terms, &fv, delta);

    // Δ₁Δ₂ ⊢ π : Δ
    let pi = crate::telescope::renaming(terms, &perm.reverse());
    // Δ₁ ⊢ ρ : Δ₁Δ₂  (we know that `as` does not depend on Δ₂)
    let rho = crate::substitute::strengthen_s(terms, delta2.len() as u32, crate::substitute::id_s());

    let t2 = apply_subst_type(terms, Tier::Scratch, pi, t);

    // Upstream is `vtys' = applySubst (composeS rho pi) vtys`, and this is the
    // same substitution applied in two steps instead of one.
    //
    // # Why it may not be composed here
    //
    // `composeS ρ σ` maps `applySubst ρ` over σ's cons run, and in Haskell
    // each of those is a *thunk*: an entry that strengthens away a variable is
    // only forced if something looks it up, and nothing ever does, because the
    // whole point of `ρ` is that `vtys` does not mention Δ₂.  This port's
    // `compose_subst` is strict, so composing forces every entry of `π` —
    // including the |Δ₂| entries that name exactly the variables `ρ` removes —
    // and `lookupS` aborts with "strengthening applied to a term with free
    // variables".  Measured: it panicked on every with-clause whose parent had
    // a pattern variable outside Δ₁, which is most of them.
    //
    // Applying the two in sequence is extensionally identical
    // (`applySubst (ρ ∘ π) = applySubst ρ . applySubst π`) and forces only the
    // entries `vtys` actually reaches.
    let vtys1 = apply_subst_vtys(terms, pi, vtys);
    let vtys2 = apply_subst_vtys(terms, rho, &vtys1);
    (delta1, delta2, perm, t2, vtys2)
}

/* -------------------------------------------------------------------------- */
/* withFunctionType                                                           */
/* -------------------------------------------------------------------------- */

/// `countWithArgs` (`TypeChecking/With.hs:176`): how many arguments each
/// with-expression contributes to the with-function's type.
pub fn count_with_args(vtys: &[Arg<(TermId, EqualityView)>]) -> usize {
    vtys.iter()
        .map(|vt| match vt.thing.1 {
            EqualityView::OtherType(_) => 1,
            EqualityView::IdiomType(_) | EqualityView::EqualityType(_) => 2,
        })
        .sum()
}

/// `countWithPats` (`TypeChecking/With.hs:187`): how many with-*patterns* the
/// with-clause must supply in this round of abstraction.
///
/// A hidden `with` (Agda issue #500) contributes no with-pattern at all, which
/// is why this is not simply [`count_with_args`].
pub fn count_with_pats(vtys: &[Arg<(TermId, EqualityView)>]) -> usize {
    vtys.iter()
        .map(|vt| match vt.thing.1 {
            EqualityView::OtherType(_) => usize::from(visible(vt)),
            EqualityView::IdiomType(_) => {
                if visible(vt) {
                    2
                } else {
                    1
                }
            }
            // "The desugaring of `rewrite` produces two new with-patterns …
            // They are always NotHidden."
            EqualityView::EqualityType(_) => 2,
        })
        .sum()
}

/// `withArguments` (`TypeChecking/With.hs:201`): the final list of with
/// expressions, after expanding the `rewrite`s.
pub fn with_arguments(
    tc: &mut Tc<'_>,
    vtys: &[Arg<(TermId, EqualityView)>],
) -> TCM<Vec<Arg<TermId>>> {
    let mut out = Vec::with_capacity(vtys.len());
    for vt in vtys {
        match vt.thing.1 {
            EqualityView::OtherType(_) => out.push(Arg::new(vt.info.clone(), vt.thing.0)),
            // ```haskell
            // (v, IdiomType t) -> do
            //   mkRefl <- getRefl
            //   return $ v :| mkRefl (defaultArg v) : []
            // ```
            // Both under the with-expression's `ArgInfo` (`fmap (Arg info)`).
            EqualityView::IdiomType(_) => {
                let v = vt.thing.0;
                let prf = crate::primitive::erase::refl_of(tc, v)?;
                out.push(Arg::new(vt.info.clone(), v));
                out.push(Arg::new(vt.info.clone(), prf));
            }
            // `(prf, EqualityType _ _ _ _ _ v _) -> unArg v :| prf : []`
            //
            // The order is load-bearing and is the direction of the whole
            // feature: the *left*-hand side of the equation is the
            // with-expression that gets abstracted, and the proof follows it.
            // Swapping the two abstracts by the proof and leaves the term
            // alone, which is a wrong accept whenever the goal happens to stay
            // well-typed.
            EqualityView::EqualityType(ref d) => {
                out.push(Arg::new(vt.info.clone(), d.lhs.1));
                out.push(Arg::new(vt.info.clone(), vt.thing.0));
            }
        }
    }
    Ok(out)
}

/// `normalise` on an [`EqualityView`].
///
/// The `EqualityType` arm used to be the identity, which was harmless only
/// while `rewrite` was refused: `withFunctionType` normalises `vtys` so that
/// `absTerm`'s *syntactic* occurrence check has a chance of firing, and an
/// un-normalised equation would abstract nothing.
pub fn normalise_equality_view(tc: &mut Tc<'_>, e: &EqualityView) -> TCM<EqualityView> {
    Ok(match e {
        EqualityView::OtherType(t) => EqualityView::OtherType(normalise_ty(tc, *t)?),
        EqualityView::IdiomType(t) => EqualityView::IdiomType(normalise_ty(tc, *t)?),
        EqualityView::EqualityType(d) => {
            let mut params = Vec::with_capacity(d.params.len());
            for (i, t) in &d.params {
                params.push((*i, crate::reduce::normalise(tc, *t)?));
            }
            EqualityView::EqualityType(Box::new(crate::monad::builtin::EqualityTypeData {
                range: d.range,
                sort: d.sort,
                name: d.name,
                params,
                ty: (d.ty.0, crate::reduce::normalise(tc, d.ty.1)?),
                lhs: (d.lhs.0, crate::reduce::normalise(tc, d.lhs.1)?),
                rhs: (d.rhs.0, crate::reduce::normalise(tc, d.rhs.1)?),
            }))
        }
    })
}

/// `etaContract` on an [`EqualityView`]: `TermLike EqualityView`
/// (`Syntax/Internal/Generic.hs:153-164`) visits the types and the
/// parameters, type, and sides of an equality, but not its sort.
fn eta_contract_equality_view(tc: &mut Tc<'_>, e: &EqualityView) -> TCM<EqualityView> {
    use crate::reflection::eta::{eta_contract, eta_contract_ty};
    Ok(match e {
        EqualityView::OtherType(t) => EqualityView::OtherType(eta_contract_ty(tc, *t)?),
        EqualityView::IdiomType(t) => EqualityView::IdiomType(eta_contract_ty(tc, *t)?),
        EqualityView::EqualityType(d) => {
            let mut params = Vec::with_capacity(d.params.len());
            for (i, t) in &d.params {
                params.push((*i, eta_contract(tc, *t)?));
            }
            EqualityView::EqualityType(Box::new(crate::monad::builtin::EqualityTypeData {
                range: d.range,
                sort: d.sort,
                name: d.name,
                params,
                ty: (d.ty.0, eta_contract(tc, d.ty.1)?),
                lhs: (d.lhs.0, eta_contract(tc, d.lhs.1)?),
                rhs: (d.rhs.0, eta_contract(tc, d.rhs.1)?),
            }))
        }
    })
}

/// `normalise` on a [`Type`].
///
/// The sort is reduced too, as upstream's `Normalise Type` instance does, and
/// it *is* read back: `splitTelForWith` takes the free variables of the
/// with-expression's type, sort included.  An instantiated sort meta left in
/// place (`?s f0`, from inferring a literal) drags `f0` into Δ₁, where the
/// with-expression is never abstracted out of its type -- a wrong accept
/// (`scripts/check-internal-oracle.sh`, `RejStrippedIllTypedLit`).
pub(crate) fn normalise_ty(tc: &mut Tc<'_>, t: Type) -> TCM<Type> {
    // `normalise` on a `Type` normalises its sort as well (`El s t`), and the
    // first thing that does is instantiate the metas in it.  `reduce_sort` is
    // only a weak-head step: a sort `Set (_l Γ)` with `_l` solved kept the
    // application `_l Γ`, whose spine names *every* variable of Γ, and
    // `splitTelForWith`'s `freeVars (OtherType t)` (which reads the sort)
    // then put all of Δ into Δ₁, so nothing in the pattern variables' types
    // was with-abstracted (stdlib `Data.List.Relation.Unary.All.Properties`'
    // `filter⁻`, `with P? x | ¬? (P? x)`, UnificationStuck).
    let t = crate::meta_vars::instantiate_full::instantiate_full_type(tc, t)?;
    // Sorts included, at every `Pi` inside as well (`instance Normalise
    // Type`): `absTerm` looks for the with-expression in them too.
    let term = crate::reduce::normalise_with_sorts(tc, t.term)?;
    let sort = crate::reduce::normalise_sort(tc, t.sort)?;
    Ok(Type { sort, term })
}

/* -------------------------------------------------------------------------- */
/* abstractTerm: typed abstraction for a constructor with-expression          */
/* -------------------------------------------------------------------------- */

/// The state of `abstractTerm`'s `abstr` pre-action: what
/// [`crate::check_internal::Action::Abstract`] carries.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AbstractHole {
    /// The temporary axiom `hole : Γ → a`.
    hole: QNameId,
    /// The type of the new variable, in Γ.
    a: Type,
    /// The with-expression, in Γ.
    u: TermId,
    /// `n = length args`, i.e. `|Γ|`.
    n: u32,
}

/// `abstr` (`Abstract.hs:185`): if `u` (raised into the current context) is a
/// prefix of `v`, and `a` equals `v`'s type `b` without leaving constraints,
/// replace `v` by `hole args es`; otherwise leave it.  The comparison is
/// rolled back either way (`s <- getTC … putTC s`).
pub(crate) fn abstr(tc: &mut Tc<'_>, h: AbstractHole, b: Type, v: TermId) -> TCM<TermId> {
    let m = tc.env.context.len() as u32;
    let Some(k) = m.checked_sub(h.n) else {
        return Ok(v);
    };
    let rho = raise_s(&mut tc.st.terms, k);
    let a1 = apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, h.a);
    let u1 = raise(&mut tc.st.terms, Tier::Scratch, k, h.u);
    let Some(es) = is_prefix_of(&mut tc.st.terms, u1, v) else {
        return Ok(v);
    };
    let mark = tc.st.undo_mark();
    let ok = crate::constraints::no_constraints(tc, |tc| crate::conversion::equal_type(tc, a1, b))
        .is_ok();
    tc.st.rollback(mark);
    if !ok {
        return Ok(v);
    }
    // `Def hole $ raise (m - n) args ++ es`, `args <- getContextArgs` being
    // Γ's identity spine *with Γ's `ArgInfo`*.  `hole : Γ → a` was built as
    // `telePi Γ a`, so its leading `Pi`s carry exactly those; a spine of
    // default (visible) arguments made the result ill-typed under a hidden
    // module parameter, `checkInternal` failed on it, and `#2763`'s
    // `catchError_` silently dropped the whole abstraction (stdlib
    // `Data.List.NonEmpty.Properties`' `rewrite`, under `{a} {A}`).
    let infos = hole_arg_infos(tc, h)?;
    let mut spine: Vec<Elim> = Vec::with_capacity(h.n as usize + es.len());
    for (i, info) in infos.into_iter().enumerate() {
        let x = tc.st.terms.var(Tier::Scratch, h.n - 1 - i as u32 + k, &[]);
        spine.push(Elim::Apply(info, x));
    }
    spine.extend(es);
    Ok(tc.st.terms.def(Tier::Scratch, h.hole, &spine))
}

/// The `ArgInfo`s of the `n` leading `Pi`s of `hole`'s type `telePi Γ a`.
fn hole_arg_infos(tc: &mut Tc<'_>, h: AbstractHole) -> TCM<Vec<crate::syntax_internal::ArgInfoId>> {
    let Some(ty) = tc.st.def_id(h.hole).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get()) else {
        return crate::monad::base::impossible();
    };
    let mut t = ty.term;
    let mut out = Vec::with_capacity(h.n as usize);
    for _ in 0..h.n {
        let Term::Pi(d, b) = tc.st.terms.view(t) else {
            return crate::monad::base::impossible();
        };
        out.push(tc.st.terms.dom(d).info);
        t = b.body.term;
    }
    Ok(out)
}

/// `abstractTerm a u b v` (`TypeChecking/Abstract.hs:168`): abstract `u : a`
/// out of `v : b`, leaving de Bruijn 0 in its place.
///
/// A constructor application is abstracted by *type*: upstream's #745 (fix of
/// #5833).  Abstracting it syntactically also hits occurrences at a different
/// type -- `inspect bar x` normalises to `[ refl ]`, and so does the unrelated
/// `inspect wrap x` inside `bar`'s unfolding -- and the with-function type
/// comes out ill-formed (`test/Succeed/Issue745b`).  So, as upstream: a
/// temporary axiom `hole : Γ → a`, a `checkInternal` pass whose pre-action
/// replaces each type-correct occurrence of `u` by `hole Γ`, then `absTerm` of
/// `hole Γ`.  Everything else is `absTerm` directly.
///
/// The whole pass runs under one undo mark, which is upstream's
/// `withFrozenMetas`, its `putTC s` and its closing `HMap.delete hole` at once:
/// the freeze, the axiom and anything the traversal touched are rolled back.
/// A failing traversal leaves `v` alone (`catchError_ … return v`, #2763), and
/// the with-function type is type-checked afterwards either way, which is what
/// keeps an abstraction that did too little from being a wrong accept.
///
/// # Deviation: a leftover `hole` is refused
///
/// `absTerm` removes every `hole Γ …` the pre-action built, since each was
/// built as a raise of the same `hole Γ`.  Were one ever left behind it would
/// name a definition the rollback has deleted, so that is checked and refused
/// rather than trusted.
pub(crate) fn abstract_term(tc: &mut Tc<'_>, a: Type, u: TermId, b: Type, v: TermId) -> TCM<TermId> {
    if !matches!(tc.st.terms.view(u), Term::Con(..)) {
        return Ok(abs_term(&mut tc.st.terms, 0, u, v));
    }
    let mark = tc.st.undo_mark();
    let r = abstract_term_typed(tc, a, u, b, v);
    tc.st.rollback(mark);
    r
}

fn abstract_term_typed(tc: &mut Tc<'_>, a: Type, u: TermId, b: Type, v: TermId) -> TCM<TermId> {
    // `hole <- qualify <$> currentModule <*> freshName_ "hole"`, and
    // `addConstant' hole defaultArgInfo a defaultAxiom`, which abstracts over
    // the context (`abstract tel`).
    let hole = crate::generalize::fresh_qname(tc, "hole");
    let tel = tc.context_telescope();
    let n = tel.len() as u32;
    let ty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel, a);
    let ty = tc.st.terms.promote_ty(ty);
    let mutual = tc.st.new_mutual_block();
    tc.st.add_definition(crate::monad::state::Definition {
        name: hole,
        ty,
        modality: agda_syntax::common::Modality::default(),
        polarity: Box::new([]),
        arg_occurrences: Vec::new(),
        generalized_params: Box::new([]),
        display: Box::new([]),
        mutual,
        compiled_rep: None,
        instance: None,
        instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
        instance_key: None,
        copy: false,
        matchable: Default::default(),
        no_compilation: false,
        injective: false,
        copattern_lhs: false,
        blocked: crate::syntax_internal::Blocker::never(),
        language: crate::monad::state::Language::WithoutK,
        the_def: Defn::Axiom {
            constr_transp: false,
        },
    });

    // `withFrozenMetas`, over the open metas only (`openMetas`), not every
    // meta of the run.
    let open: Vec<agda_syntax::common::MetaId> = tc.st.open_metas().collect();
    for m in open {
        if tc.st.meta(m).instantiation.is_open() {
            tc.st.set_frozen(m, crate::monad::base::Frozen::Frozen);
        }
    }

    let h = AbstractHole { hole, a, u, n };
    let res = match crate::check_internal::check_internal_with(
        tc,
        crate::check_internal::Action::Abstract(h),
        v,
        crate::monad::base::Comparison::CmpLeq,
        b,
    ) {
        Ok(res) => res,
        // `catchError_ … $ \ err -> return v`.
        Err(_) => v,
    };

    // `absTerm 0 (Def hole args) res`.
    let hole_args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    let hole_term = tc.st.terms.def(Tier::Scratch, hole, &hole_args);
    let out = abs_term(&mut tc.st.terms, 0, hole_term, res);

    // The leftover check (see "Deviation" above).  It is syntactic, through
    // solved metas only: an *open* meta cannot mention `hole`, since every
    // meta older than `hole` is frozen for the pass and anything the pass
    // assigned is rolled back with it.  (`any_defs_term`, used here before,
    // reads an open meta as mentioning every name, which refused every `with
    // … in eq` whose goal still had an open meta: stdlib Data.Fin.Properties'
    // `combine-surjective` and its 800-module cone.)
    let full = crate::meta_vars::instantiate_full::instantiate_full(tc, out)?;
    if crate::meta_vars::mentions_def(tc, full, hole) {
        return Err(TCErr::NotImplemented(
            "with-abstraction left a `hole` behind (TypeChecking/Abstract.hs abstractTerm)",
        ));
    }
    Ok(out)
}

/// `abstractType r a v (El s b) = El (absTerm 0 v s) <$> abstractTerm a v (sort s) b`
/// (`TypeChecking/Abstract.hs:45`), without the `RewritesNothing` warning,
/// which the caller issues.
pub(crate) fn abstract_type(tc: &mut Tc<'_>, a: Type, v: TermId, b: Type) -> TCM<Type> {
    let sort = abs_sort(&mut tc.st.terms, 0, v, b.sort);
    let s_ty = crate::check_internal::sort_as_type(tc, b.sort);
    let term = abstract_term(tc, a, v, s_ty, b.term)?;
    Ok(Type { sort, term })
}

/// `piAbstractTerm info v a b` (`TypeChecking/Abstract.hs:57`):
/// `(w : a) → b[w/v]`.
fn pi_abstract_term(
    tc: &mut Tc<'_>,
    info: &ArgInfo,
    v: TermId,
    a: Type,
    b: Type,
) -> TCM<Type> {
    let c = abstract_type(tc, a, v, b)?;
    let dom = crate::rules::term::mk_dom(tc, info, a);
    let mut tel = Tele::empty();
    tel.extend(agda_utils::intern("w"), dom);
    Ok(crate::telescope::tele_pi(
        &mut tc.st.terms,
        Tier::Scratch,
        &tel,
        c,
    ))
}

/// `swap01` (`TypeChecking/Abstract.hs:299`):
/// `applySubst (var 1 :# liftS 1 (raiseS 1))`, i.e. exchange de Bruijn 0 and 1.
fn swap01(terms: &mut Terms, t: Type) -> Type {
    let v1 = terms.var(Tier::Scratch, 1, &[]);
    let r1 = raise_s(terms, 1);
    let lifted = crate::substitute::lift_s(terms, 1, r1);
    let rho = crate::substitute::cons_s(terms, v1, lifted);
    apply_subst_type(terms, Tier::Scratch, rho, t)
}

/// `piAbstract` (`TypeChecking/Abstract.hs:79`), for the two `EqualityView`s
/// this port elaborates.
fn pi_abstract(tc: &mut Tc<'_>, vty: &Arg<(TermId, EqualityView)>, b: Type) -> TCM<Type> {
    match vty.thing.1 {
        EqualityView::OtherType(a) => pi_abstract_term(tc, &vty.info, vty.thing.0, a, b),
        EqualityView::IdiomType(a) => pi_abstract_idiom(tc, &vty.info, vty.thing.0, a, b),
        EqualityView::EqualityType(ref d) => {
            let d = d.clone();
            pi_abstract_equality(tc, vty, &d, b)
        }
    }
}

/// The `IdiomType` arm of `piAbstract` (`TypeChecking/Abstract.hs:80`), for
/// `with e in eq`:
///
/// `piAbstract (v, a) b[v, refl v] = (w : a) (eq : v ≡ w) → b[w, eq]`
///
/// ```haskell
/// piAbstract (Arg info (v, IdiomType a)) b = do
///   refl <- getRefl
///   eq <- addContext ("w", defaultDom a) $ do
///     eqName <- primEqualityName
///     eqTy <- defType <$> getConstInfo eqName
///     TelV eqTel _ <- telView eqTy
///     tel  <- newTelMeta (telFromList $ dropEnd 3 $ telToList eqTel)
///     let !eq = Def eqName $! map' Apply $! map' (setHiding Hidden) tel
///                  ++! [ setHiding Hidden $ defaultArg $ raise 1 $ unEl a
///                      , defaultArg (raise 1 v)
///                      , defaultArg (var 0) ]
///     sort <- newSortMeta
///     return $ El sort eq
///   b <- abstractType empty a v b
///   b <- addContext ("w", defaultDom a) $
///          abstractType empty eq (refl (defaultArg (var 0))) b
///   pure $ mkPi (setHiding (getHiding info) $ defaultDom ("w", a))
///        $ mkPi (setHiding NotHidden        $ defaultDom ("eq", eq))
///        $ b
/// ```
///
/// The metas (the equality's leading parameters, and the sort) are solved by
/// the `checkType withFunType` that follows (`Rules/Def.hs:1223`), as
/// upstream relies on; one left unsolved there is a rejection.
fn pi_abstract_idiom(
    tc: &mut Tc<'_>,
    info: &ArgInfo,
    v: TermId,
    a: Type,
    b: Type,
) -> TCM<Type> {
    let mut hidden = common::default_arg_info();
    hidden.hiding = common::Hiding::Hidden;
    let dom_w_default = crate::rules::term::mk_dom(tc, &common::default_arg_info(), a);
    let mut tel_w = Tele::empty();
    tel_w.extend(agda_utils::intern("w"), dom_w_default);

    // `eq <- addContext ("w", defaultDom a) $ do …`
    let eq_name = crate::monad::builtin::prim_equality_name(tc)?;
    let Some(eq_def) = tc.st.def_id(eq_name).and_then(|i| tc.st.definition(i)) else {
        return crate::monad::base::impossible();
    };
    let eq_ty = eq_def.ty.get();
    let (eq_tel, _) = crate::telescope::tele_view(&mut tc.st.terms, eq_ty);
    let Some(npre) = eq_tel.entries.len().checked_sub(3) else {
        // `bindBuiltinEquality` has checked the shape; `dropEnd 3` of a
        // shorter telescope would be empty upstream and the application
        // ill-formed.
        return Err(TCErr::NotImplemented(
            "BUILTIN EQUALITY with fewer than three arguments (piAbstract IdiomType)",
        ));
    };
    let pre = Tele { entries: eq_tel.entries[..npre].to_vec() };
    let eq = tc.add_context_tele(&tel_w, |tc| {
        // `tel <- newTelMeta (…)`: one meta per entry, each typed by the
        // metas before it.
        let mut ms: Vec<TermId> = Vec::with_capacity(pre.len());
        for e in &pre.entries {
            let ty = crate::rules::term::dom_type(tc, e.dom);
            let rev: Vec<TermId> = ms.iter().rev().copied().collect();
            let rho = crate::substitute::parallel_s(&mut tc.st.terms, &rev);
            let ty = apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, ty);
            let (_, m) = crate::meta_vars::new_value_meta(tc, ty)?;
            ms.push(m);
        }
        let hid = tc.st.terms.intern_arg_info(hidden.clone());
        let vis = tc.st.terms.intern_arg_info(common::default_arg_info());
        let mut es: Vec<Elim> = ms.iter().map(|&m| Elim::Apply(hid, m)).collect();
        let a1 = raise(&mut tc.st.terms, Tier::Scratch, 1, a.term);
        let v1 = raise(&mut tc.st.terms, Tier::Scratch, 1, v);
        let w = tc.st.terms.var(Tier::Scratch, 0, &[]);
        es.push(Elim::Apply(hid, a1));
        es.push(Elim::Apply(vis, v1));
        es.push(Elim::Apply(vis, w));
        let term = tc.st.terms.def(Tier::Scratch, eq_name, &es);
        // `sort <- newSortMeta`.
        let sort = crate::meta_vars::new_sort_meta(tc)?;
        Ok::<_, TCErr>(Type { sort, term })
    })?;

    // "We abstract over v as w first, then over `refl w` at type `v ≡ w`
    // so that we only replace those `refl v` subterms of the original term
    // that become ill-typed after abstracting v."
    let b = abstract_type(tc, a, v, b)?;
    let b = tc.add_context_tele(&tel_w, |tc| {
        let w = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let refl_w = crate::primitive::erase::refl_of(tc, w)?;
        abstract_type(tc, eq, refl_w, b)
    })?;

    let mut info_w = common::default_arg_info();
    info_w.hiding = info.hiding;
    let dom_w = crate::rules::term::mk_dom(tc, &info_w, a);
    let dom_eq = crate::rules::term::mk_dom(tc, &common::default_arg_info(), eq);
    let mut tel = Tele::empty();
    tel.extend(agda_utils::intern("w"), dom_w);
    tel.extend(agda_utils::intern("eq"), dom_eq);
    Ok(crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel, b))
}

/// The `EqualityViewType` arm of `piAbstract` — what a `rewrite` clause
/// desugars to:
///
/// `piAbstract (prf, Eq a v v') b[v,prf] = (w : a) (w' : Eq a w v') → b[w, w']`
///
/// Upstream (`TypeChecking/Abstract.hs:112`):
///
/// ```text
/// s <- sortOf a
/// let prfTy = equalityUnview eqt ; vTy = El s a
/// b <- abstractType empty prfTy prf b
/// b <- addContext ("w", prfTy) $ abstractType r (raise 1 vTy) (unArg $ raise 1 v) b
/// return . funType "lhs" vTy . funType "equality" eqTy' . swap01 $ b
///   where eqTy' = equalityUnview (raise 1 eqt){ _eqtLhs = _eqtLhs (raise 1 eqt) $> var 0 }
/// ```
///
/// # The two abstractions, and why the order is the whole feature
///
/// The proof is abstracted **first** and the equation's *left*-hand side
/// second, so that after `swap01` the binders come out as
/// `(lhs : A) (equality : lhs ≡ v')`.  The generated with-clause matches `_`
/// and `refl` against those two, and unifying `refl : lhs ≡ v'` forces
/// `lhs := v'` — which is what turns the goal's occurrences of `v` into `v'`.
///
/// Abstracting `_eqtRhs` here instead would rewrite in the opposite direction
/// and *still* produce a well-typed with-function, so a plain type error does
/// not distinguish the two; `scripts/rewrite-oracle`'s `RejBackwards` and
/// `AccDirection` rows are the must-fail for exactly that.
///
/// # Deviation: the range is `_eqtRange`, not an argument
///
/// Upstream threads the `rewrite` expression's range through
/// `EqualityTypeData`'s own `_eqtRange` field, and so does this: the field had
/// no reader in this port before `rewrite` landed.
fn pi_abstract_equality(
    tc: &mut Tc<'_>,
    vty: &Arg<(TermId, EqualityView)>,
    d: &crate::monad::builtin::EqualityTypeData,
    b: Type,
) -> TCM<Type> {
    let prf = vty.thing.0;
    let a = d.ty.1;
    // `s <- sortOf a`.  This port's `sortOf` refuses where upstream's is
    // `__IMPOSSIBLE__`; see its doc comment.
    let s = crate::check_internal::sort_of(tc, a)?;
    let v_ty = Type { sort: s, term: a };

    // `b <- abstractType empty prfTy prf b`.  `empty` is upstream's "do not
    // warn": failing to abstract the *proof* is not what "the rewrite did not
    // fire" means.
    let prf_ty = crate::monad::builtin::equality_unview(
        tc,
        &EqualityView::EqualityType(Box::new(d.clone())),
    );
    let b = abstract_type(tc, prf_ty, prf, b)?;

    // `addContext ("w", prfTy) $ abstractType r (raise 1 vTy) (raise 1 v) b`.
    // The `addContext` is load-bearing now that a constructor `v` is abstracted
    // by type: the temporary `hole` is abstracted over the context, and the
    // comparison runs in it.
    let lhs1 = raise(&mut tc.st.terms, Tier::Scratch, 1, d.lhs.1);
    let rho_v = raise_s(&mut tc.st.terms, 1);
    let v_ty1 = apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho_v, v_ty);
    let dom_w = crate::rules::term::mk_dom(tc, &vty.info, prf_ty);
    let mut tel_w = Tele::empty();
    tel_w.extend(agda_utils::intern("w"), dom_w);
    let b = tc.add_context_tele(&tel_w, |tc| abstract_type(tc, v_ty1, lhs1, b))?;

    // `unless (null r || 0 `freeIn` c) $ warning RewritesNothing` (issue #7973).
    if d.range != crate::monad::base::RangeId::NONE
        && !crate::free::free_in(&mut tc.st.terms, 0, &b.term)
    {
        // `prettyWarning RewritesNothing` (`Pretty/Warning.hs:777`) is
        // `fsep $ pwords "`rewrite' did not apply"` — a backquote, which
        // `Utils.cleanOutput` normalises to `'` on both sides.
        // The live `envCall` is the `CheckClause` of the clause whose
        // right-hand side this is.
        crate::warning_pretty::warn_in_clause(
            tc,
            "RewritesNothing",
            d.range,
            Some("`rewrite' did not apply".to_owned()),
        );
    }

    // `eqTy' = equalityUnview (raise 1 eqt){ _eqtLhs = … $> var 0 }`.
    let rho1 = raise_s(&mut tc.st.terms, 1);
    let mut eqt1 = apply_subst_eqt(&mut tc.st.terms, rho1, d);
    eqt1.lhs = (eqt1.lhs.0, tc.st.terms.var(Tier::Scratch, 0, &[]));
    let eq_ty = crate::monad::builtin::equality_unview(
        tc,
        &EqualityView::EqualityType(Box::new(eqt1)),
    );

    // `funType "lhs" vTy . funType "equality" eqTy' . swap01 $ b`.
    let b = swap01(&mut tc.st.terms, b);
    let dom_lhs = crate::rules::term::mk_dom(tc, &vty.info, v_ty);
    let dom_eq = crate::rules::term::mk_dom(tc, &vty.info, eq_ty);
    let mut tel = Tele::empty();
    tel.extend(agda_utils::intern("lhs"), dom_lhs);
    tel.extend(agda_utils::intern("equality"), dom_eq);
    Ok(crate::telescope::tele_pi(
        &mut tc.st.terms,
        Tier::Scratch,
        &tel,
        b,
    ))
}


/// A cubical boundary (`Boundary' Int Term`, `Syntax/Internal.hs`): for the
/// interval variable with de Bruijn index `i`, the term at `i = i0` and the
/// term at `i = i1`.
pub type Boundary = Vec<(u32, TermId, TermId)>;

/// `iApplyVars` (`Telescope/Path.hs:110`): "Collect the interval copattern
/// variables as list of de Bruijn indices."
pub fn i_apply_vars(ps: &[NamedArg<DeBruijnPattern>]) -> Vec<u32> {
    let mut out = Vec::new();
    let mut work: Vec<&DeBruijnPattern> = ps.iter().rev().map(|p| &p.thing.thing).collect();
    while let Some(p) = work.pop() {
        match p {
            Pattern::IApplyP(_, _, _, x) => out.push(x.index),
            Pattern::DefP(_, _, qs) | Pattern::ConP(_, _, qs) => {
                work.extend(qs.iter().rev().map(|q| &q.thing.thing));
            }
            Pattern::VarP(..) | Pattern::ProjP(..) | Pattern::LitP(..) | Pattern::DotP(..) => {}
        }
    }
    out
}

/// `arityPiPath` (`Telescope/Path.hs:101`): "arity of the type, including
/// both Pi and Path.  Does not reduce the type."
///
/// ```haskell
/// arityPiPath t = do
///   piOrPath t >>= \case
///     Left (_, u) -> (+ 1) <$> arityPiPath (unAbs u)
///     Right _     -> return 0
/// ```
///
/// A path `PathP A x y` is one binder followed by `A @ var 0`.
pub fn arity_pi_path(tc: &mut Tc<'_>, t: Type) -> u32 {
    let mut n = 0;
    let mut t = t;
    loop {
        // Lazy substitution: read the forced node.
        t.term = tc.st.terms.force(t.term);
        if let Term::Pi(_, cod) = tc.st.terms.view(t.term) {
            // Only the shape is read, so a `NoAbs` body is not raised.
            n += 1;
            t = cod.body;
            continue;
        }
        let crate::monad::builtin::PathView::PathType {
            sort,
            ty: (_, line),
            ..
        } = crate::monad::builtin::path_view(tc, t)
        else {
            return n;
        };
        n += 1;
        let line1 = raise(&mut tc.st.terms, Tier::Scratch, 1, line);
        let info = tc.st.terms.intern_arg_info(common::default_arg_info());
        let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let body = crate::substitute::apply_elims(
            &mut tc.st.terms,
            Tier::Scratch,
            line1,
            &[Elim::Apply(info, v0)],
        );
        t = Type { sort, term: body };
    }
}

/// `teleElims tel bs` (`Telescope.hs:595`): the telescope's variables as
/// eliminations, an interval variable with a boundary becoming the `IApply`
/// that carries its endpoints.
pub fn tele_elims(tc: &mut Tc<'_>, tel: &Telescope, bs: &Boundary) -> Vec<Elim> {
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, tel);
    if bs.is_empty() {
        return args;
    }
    let n = tel.len() as u32;
    args.into_iter()
        .enumerate()
        .map(|(k, e)| {
            let i = n - 1 - k as u32;
            match (e, bs.iter().find(|(j, _, _)| *j == i)) {
                (Elim::Apply(_, p), Some(&(_, t, u))) => Elim::IApply(t, u, p),
                (e, _) => e,
            }
        })
        .collect()
}

/// `telePiPath_ tel t bndry` (`Telescope/Path.hs:90`, over `telePiPath`,
/// `:35`): `tel → t`, except that an interval variable of `tel` with a
/// boundary is bound by a `PathP` instead of a `Pi`.
///
/// ```haskell
/// loop (x:xs) (ExtendTel a tel) = do
///     b <- traverse (loop xs) tel
///     case List.find ((x ==) . fst) bs of
///       Just (_,(u0,u1)) -> do
///         let names = teleArgNames $ unAbs tel
///         l <- getLevel b
///         return $ El (Type l) $ pathP `apply`
///           [ argH (Level l), argN (Lam defaultArgInfo (unEl <$> b))
///           , argN $ lams names u0, argN $ lams names u1 ]
///       Nothing -> return $ El (mkPiSort a b) (Pi a (reAbs b))
/// ```
///
/// with `lams args tm = strengthenS impossible 1 `applySubst` foldr Lam tm
/// args`: the endpoint is abstracted over the rest of the telescope and then
/// taken out of the scope of the interval variable itself (it is a face, so
/// the variable does not occur).  `bndry` is in the context extended by all of
/// `tel`; the ambient context is the one `tel` lives in.
///
/// `getLevel`'s failure (the codomain is not in `Type l` for an `l`
/// independent of the interval variable) is upstream's
/// `[PathAbstractionFailed]`, raised here too.
pub fn tele_pi_path_(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    t: Type,
    bndry: &Boundary,
) -> TCM<Type> {
    let n = tel.len();
    let mut out = t;
    for k in (0..n).rev() {
        let x = (n - 1 - k) as u32;
        let single = Telescope {
            entries: vec![tel.entries[k].clone()],
        };
        let Some(&(_, u0, u1)) = bndry.iter().find(|(i, _, _)| *i == x) else {
            // `Nothing -> Create a Π type.`: `Pi a (reAbs b)` with `reAbs = id`.
            out = crate::telescope::tele_pi_abs(&mut tc.st.terms, Tier::Scratch, &single, out);
            continue;
        };
        // `getLevel b`, with `b` under `tel`'s first `k + 1` entries.
        let prefix = Telescope {
            entries: tel.entries[..=k].to_vec(),
        };
        let cod = out;
        let l = tc.add_context_tele(&prefix, |tc| {
            let s = crate::conversion::sorts::reduce_sort(tc, cod.sort)?.ignore();
            Ok::<_, TCErr>(match tc.st.terms.view_sort(s) {
                Sort::Univ(crate::syntax_internal::Univ::UType, l) => {
                    Some(tc.st.terms.level_term(Tier::Scratch, l))
                }
                _ => None,
            })
        })?;
        let l = match l {
            Some(l) if !crate::free::free_in(&mut tc.st.terms, 0, &l) => l,
            _ => {
                // `_ -> typeError $ PathAbstractionFailed b`
                // (`Telescope/Path.hs:71`, issue #7803).
                return crate::rules::type_error(tc, TypeError::PathAbstractionFailed);
            }
        };
        // `strengthenS impossible 1`.
        let strengthen = {
            let d = tc
                .st
                .terms
                .dummy(Tier::Scratch, agda_utils::intern("telePiPath"), &[]);
            crate::substitute::singleton_s(&mut tc.st.terms, d)
        };
        let l0 = apply_subst_term(&mut tc.st.terms, Tier::Scratch, strengthen, l);
        // `lams names u`.
        let mut ends = [u0, u1];
        for u in &mut ends {
            let mut v = *u;
            for e in tel.entries[k + 1..].iter().rev() {
                let info = tc.st.terms.dom(e.dom).info;
                v = tc.st.terms.lam(Tier::Scratch, info, Abs::abs(e.name, v));
            }
            if crate::free::free_in(&mut tc.st.terms, 0, &v) {
                // `strengthenS impossible`: a boundary term is a face.
                return crate::monad::base::impossible();
            }
            *u = apply_subst_term(&mut tc.st.terms, Tier::Scratch, strengthen, v);
        }
        let pathp = crate::monad::builtin::get_builtin_(
            tc.st,
            agda_syntax::builtin::BuiltinId::BuiltinPathP,
        )?;
        let info = tc.st.terms.intern_arg_info(common::default_arg_info());
        let line = tc
            .st
            .terms
            .lam(Tier::Scratch, info, Abs::abs(tel.entries[k].name, cod.term));
        let mut b = crate::primitive::build::Build::new(tc);
        let f = b.happ(pathp, l0);
        let f = b.app(f, line);
        let f = b.app(f, ends[0]);
        let f = b.app(f, ends[1]);
        out = b.el_at(l0, f);
    }
    Ok(out)
}

/// `withFunctionType Δ₁ vtys Δ₂ b bndry` (`TypeChecking/With.hs:138`):
/// `Δ₁ → wtel → Δ₂′ → b′`, plus the number of with-arguments and of
/// with-patterns.
///
/// `bndry` is the boundary of the right-hand side, in `Δ₁.Δ₂`: one entry per
/// interval (path copattern) variable of the parent clause.  The entries for
/// `Δ₂` make the inner `telePiPath_ Δ₂ b bndry` a `PathP`, which is then
/// normalised *before* the with-expressions are abstracted (so an endpoint
/// that is a with-expression becomes the with-variable); the entries for `Δ₁`
/// are abstracted over `wtel.Δ₂` for the outer one (`bndry'`).
pub fn with_function_type(
    tc: &mut Tc<'_>,
    delta1: &Telescope,
    vtys: &[Arg<(TermId, EqualityView)>],
    delta2: &Telescope,
    b: Type,
    bndry: &Boundary,
) -> TCM<(Type, (usize, usize))> {
    let delta1_owned = delta1.clone();
    let delta2_owned = delta2.clone();
    let vtys_owned = vtys.to_vec();
    let sd2 = delta2.len() as u32;
    let (wd2b, vtys, bndry1) = tc.add_context_tele(&delta1_owned, |tc| {
        // `d2b <- telePiPath_ delta2 b bndry` (`With.hs:145`).  With no
        // boundary this is `telePi_`.
        let d2b = if bndry.is_empty() {
            crate::telescope::tele_pi_abs(&mut tc.st.terms, Tier::Scratch, &delta2_owned, b)
        } else {
            tele_pi_path_(tc, &delta2_owned, b, bndry)?
        };
        // `d2b <- normalise d2b; d2b <- etaContract d2b` (`With.hs:148-150`).
        let d2b = normalise_ty(tc, d2b)?;
        let d2b = crate::reflection::eta::eta_contract_ty(tc, d2b)?;

        // `vtys <- etaContract =<< normalise vtys` (`With.hs:153`).  Both
        // sides are contracted, so an occurrence `λ x → f x` in the goal is
        // found by a with-expression `f` (`Succeed/Issue365`), and vice versa.
        let mut norm: Vec<Arg<(TermId, EqualityView)>> = Vec::with_capacity(vtys_owned.len());
        for vt in &vtys_owned {
            let v = crate::reduce::normalise(tc, vt.thing.0)?;
            let v = crate::reflection::eta::eta_contract(tc, v)?;
            let e = normalise_equality_view(tc, &vt.thing.1)?;
            let e = eta_contract_equality_view(tc, &e)?;
            norm.push(Arg::new(vt.info.clone(), (v, e)));
        }

        // `RAGDA_WITH_DEBUG`: what is abstracted from what, after normalising.
        if std::env::var_os("RAGDA_WITH_DEBUG").is_some() {
            tc.st.terms.force_deep_ty(d2b);
            eprintln!(
                "with-abstraction: goal {}",
                agda_syntax::common::pretty::render(&crate::pretty::raw_type(&tc.st.terms, d2b)),
            );
            for vt in &norm {
                tc.st.terms.force_deep(vt.thing.0);
                eprintln!(
                    "with-abstraction: over {}",
                    agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, vt.thing.0)),
                );
                if let EqualityView::EqualityType(d) = &vt.thing.1 {
                    tc.st.terms.force_deep(d.lhs.1);
                    eprintln!(
                        "with-abstraction: rewrite lhs {}",
                        agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, d.lhs.1)),
                    );
                }
            }
        }
        // `wd2b <- foldrM piAbstract d2b vtys`: the *last* with-expression is
        // abstracted first, so that the binders come out in source order.
        let mut acc = d2b;
        for vt in norm.iter().rev() {
            acc = pi_abstract(tc, vt, acc)?;
        }

        // ```haskell
        // TelV wtel _ <- telViewUpTo nwithargs wd2b
        // -- select the boundary for "Δ₁" abstracting over "wΓ.Δ₂"
        // let bndry' = Boundary [(i - sd2,(lams u0, lams u1)) | (i,(u0,u1)) <- theBoundary bndry, i >= sd2]
        //       where sd2 = size delta2
        //             lams = teleNoAbs wtel . abstract delta2
        // ```
        let mut bndry1: Boundary = Vec::new();
        if bndry.iter().any(|(i, _, _)| *i >= sd2) {
            let nwithargs = count_with_args(&norm);
            let (wtel, _) =
                crate::telescope::tele_view_up_to(&mut tc.st.terms, nwithargs, acc);
            if wtel.len() != nwithargs {
                return crate::monad::base::impossible();
            }
            for &(i, u0, u1) in bndry.iter().filter(|(i, _, _)| *i >= sd2) {
                let mut ends = [u0, u1];
                for u in &mut ends {
                    let mut v = *u;
                    // `abstract delta2`.
                    for e in delta2_owned.entries.iter().rev() {
                        let info = tc.st.terms.dom(e.dom).info;
                        v = tc.st.terms.lam(Tier::Scratch, info, Abs::abs(e.name, v));
                    }
                    // `teleNoAbs wtel`.
                    for e in wtel.entries.iter().rev() {
                        let info = tc.st.terms.dom(e.dom).info;
                        v = tc.st.terms.lam(Tier::Scratch, info, Abs::no_abs(e.name, v));
                    }
                    *u = v;
                }
                bndry1.push((i - sd2, ends[0], ends[1]));
            }
        }
        Ok::<_, TCErr>((acc, norm, bndry1))
    })?;

    let nwithargs = count_with_args(&vtys);
    let nwithpats = count_with_pats(&vtys);
    // `d1wd2b <- telePiPath_ delta1 wd2b bndry'` (`With.hs:169`).
    // `telePiPath_ = telePiPath id …`: every binder stays an `Abs`, used or
    // not, so the type prints `(q : Q p) → Set₁` (`test/Fail/Issue206`).
    let d1wd2b = if bndry1.is_empty() {
        crate::telescope::tele_pi_abs(&mut tc.st.terms, Tier::Scratch, delta1, wd2b)
    } else {
        tele_pi_path_(tc, delta1, wd2b, &bndry1)?
    };
    Ok((d1wd2b, (nwithargs, nwithpats)))
}

/* -------------------------------------------------------------------------- */
/* stripWithClausePatterns                                                    */
/* -------------------------------------------------------------------------- */

/// `expandLitPattern` (`TypeChecking/Patterns/Abstract.hs`): a natural-number
/// literal pattern becomes the corresponding `suc`/`zero` tower, so that a
/// with-clause written `f 0 | …` can be factored through a parent clause
/// written `f zero | …` and vice versa.
///
/// Upstream rejects a negative literal and one larger than 20 outright
/// (`NegativeLiteralInPattern`, `TooBigLiteralInPattern`); both are refused
/// here instead of being decided, because neither can reach this point without
/// the left-hand side having already accepted the same literal.
pub(crate) fn expand_lit_pattern(tc: &mut Tc<'_>, p: a::Pattern) -> TCM<a::Pattern> {
    let a::Pattern::LitP(lp) = &p else {
        return Ok(p);
    };
    let agda_syntax::literal::Literal::LitNat(n) = &lp.literal else {
        return Ok(p);
    };
    // `n < 0 -> negLit; n > 20 -> tooBig`: both are errors upstream and are
    // left to the ordinary left-hand-side checker here, so the literal is
    // simply not expanded and the shapes stop matching.
    let Ok(n) = u32::try_from(n.clone()) else {
        return Ok(p);
    };
    if n > 20 {
        return Ok(p);
    }
    let (Some(z), Some(s)) = (
        crate::monad::builtin::get_builtin_name(tc.st, agda_syntax::builtin::BuiltinId::BuiltinZero),
        crate::monad::builtin::get_builtin_name(tc.st, agda_syntax::builtin::BuiltinId::BuiltinSuc),
    ) else {
        return Ok(p);
    };
    let info = lp.info.clone();
    let cinfo = agda_syntax::info::ConPatInfo::new(
        common::ConOrigin::ConOCon,
        info,
        agda_syntax::info::ConPatLazy::ConPatEager,
    );
    let zname = tc.st.terms.qname(z).clone();
    let sname = tc.st.terms.qname(s).clone();
    let mut out = a::Pattern::ConP(Box::new(a::pat::ConP {
        info: cinfo.clone(),
        name: a::name::AmbiguousQName::unambiguous(zname),
        args: Box::new([]),
    }));
    for _ in 0..n {
        out = a::Pattern::ConP(Box::new(a::pat::ConP {
            info: cinfo.clone(),
            name: a::name::AmbiguousQName::unambiguous(sname.clone()),
            args: Box::new([Arg::new(
                common::default_arg_info(),
                unnamed(out),
            )]),
        }));
    }
    Ok(out)
}

/// The inverse of [`expand_lit_pattern`]: the natural number a `suc`/`zero`
/// tower of constructor patterns denotes, if that is all it is.
///
/// Needed because this port's left-hand side keeps a natural-number literal as
/// `LitP` where upstream's has already expanded it; see the call site.
fn nat_of_con_pattern(tc: &mut Tc<'_>, p: &a::Pattern) -> Option<u32> {
    let z = crate::monad::builtin::get_builtin_name(
        tc.st,
        agda_syntax::builtin::BuiltinId::BuiltinZero,
    )?;
    let s = crate::monad::builtin::get_builtin_name(
        tc.st,
        agda_syntax::builtin::BuiltinId::BuiltinSuc,
    )?;
    let mut n: u32 = 0;
    let mut cur = p;
    loop {
        let a::Pattern::ConP(cp) = cur else { return None };
        // An ambiguous name here would be a genuinely ambiguous constructor;
        // only the unambiguous case is decided.
        let [name] = &cp.name.get_ambiguous().to_vec()[..] else {
            return None;
        };
        let qid = tc.st.terms.intern_qname(name.clone());
        if qid == z {
            return if cp.args.is_empty() { Some(n) } else { None };
        }
        if qid != s {
            return None;
        }
        let [arg] = &cp.args[..] else { return None };
        n = n.checked_add(1)?;
        cur = &arg.thing.thing;
        // Bound the walk the way `expandLitPattern` bounds its expansion.
        if n > 20 {
            return None;
        }
    }
}

/// `implicit` in `stripWithClausePatterns`' "out of parent-clause patterns"
/// case: a pattern this port itself inserted, which may be dropped.
fn is_inserted_implicit(p: &a::Pattern) -> bool {
    match p {
        a::Pattern::WildP(_) => true,
        a::Pattern::ConP(c) => c.info.origin == common::ConOrigin::ConOSystem,
        _ => false,
    }
}

/// `fmap projOrig <$> isProjection d` (`Monad/Signature.hs`): the original of a
/// proper projection or of a projection-like function, `None` for anything
/// else.
fn proj_orig(tc: &Tc<'_>, d: QNameId) -> Option<QNameId> {
    let def = tc.st.def_id(d).and_then(|i| tc.st.definition(i))?;
    match &def.the_def {
        Defn::Function(f) => f.projection.as_ref().and_then(|p| p.orig.or(p.like_orig)),
        _ => None,
    }
}

/// `typeError $ WithClausePatternMismatch p q`.
fn mismatch<T>(tc: &mut Tc<'_>) -> TCM<T> {
    crate::rules::type_error(tc, TypeError::WithClausePatternMismatch)
}

/// A `NamedArg<A.Pattern>` with the same wrapper and a different pattern.
fn set_named_arg(p: &NamedArg<a::Pattern>, q: a::Pattern) -> NamedArg<a::Pattern> {
    let mut out = p.clone();
    out.thing.thing = q;
    out
}

/// `makeWildP`: a `WildP`, keeping the argument info.
fn make_wild_p(p: &NamedArg<a::Pattern>) -> NamedArg<a::Pattern> {
    set_named_arg(
        p,
        a::Pattern::WildP(Box::new(agda_syntax::info::pat_no_range())),
    )
}

/// `stripWithClausePatterns cxtNames parent f t Δ qs np π ps = ps'`
/// (`TypeChecking/With.hs:370`).
///
/// Factors the with-clause's patterns `ps` through the parent's internal
/// patterns `qs`, so that `ps = qs[ps']`.  **This is the check that a
/// with-clause's left-hand side really is an instance of its parent's**; see
/// the module header.
///
/// # What is refused rather than guessed
///
/// | parent pattern `q` | with-clause pattern `p` | here |
/// |---|---|---|
/// | `ProjP` (copattern) | not a `ProjP` naming the same original projection | mismatch, as upstream |
/// | `DefP` | anything | upstream's `__IMPOSSIBLE__`; refused |
/// | `IApplyP` | anything | kept, as a variable |
/// | `ConP` | `A.RecP` | refused — needs `insertMissingFields` |
/// | anything | `A.PatternSynP` | expanded on entry (`With.hs:372`); a survivor is refused |
///
/// Everything else is decided: a shape that does not match is
/// [`TypeError::WithClausePatternMismatch`], exit 42, as upstream.
#[allow(clippy::too_many_arguments)]
pub fn strip_with_clause_patterns(
    tc: &mut Tc<'_>,
    cxt_names: &[a::name::Name],
    parent: QNameId,
    t: Type,
    delta: &Telescope,
    qs: &[NamedArg<DeBruijnPattern>],
    npars: usize,
    perm: &Permutation,
    ps: Vec<NamedArg<a::Pattern>>,
) -> TCM<(Vec<a::ProblemEq>, Vec<NamedArg<a::Pattern>>)> {
    // "Andreas, 2014-03-05 expand away pattern synoyms (issue 1074)":
    // `ps <- expandPatternSynonyms ps` (`With.hs:372`).
    let ps = crate::rules::expand_pattern_synonyms(tc, ps)?;
    // `let paramPat i _ = A.VarP (A.mkBindName (cxtNames !! i))
    //      ps' = zipWith (fmap . fmap . paramPat) [0..] (take npars qs) ++ ps`
    //
    // Issue #2303: the module-parameter instantiations live in `qs`, so `t`
    // must be the parent's *top-level* type and `ps` must be given patterns for
    // the parameters before stripping.  The names are the ambient context's, so
    // that the with-function's clauses can refer to the module parameters.
    if npars > cxt_names.len() || npars > qs.len() {
        return crate::monad::base::impossible();
    }
    let mut ps2: Vec<NamedArg<a::Pattern>> = Vec::with_capacity(npars + ps.len());
    for (i, q) in qs.iter().take(npars).enumerate() {
        ps2.push(Arg::new(
            q.info.clone(),
            agda_syntax::common::Named {
                name: q.thing.name.clone(),
                thing: a::Pattern::VarP(Box::new(a::mk_bind_name(cxt_names[i].clone()))),
            },
        ));
    }
    ps2.extend(ps);

    let psi = crate::rules::lhs::insert_implicit_patterns_t(
        tc,
        crate::rules::ExpandHidden::ExpandLast,
        ps2,
        t,
    )?;

    let delta_owned = delta.clone();
    let qs_owned: Vec<NamedArg<DeBruijnPattern>> = qs.to_vec();
    // "Andreas, 2015-11-09 Issue 1710: self starts with parent-function, not
    // with-function!" (`With.hs:391`): `strip (Def parent []) t psi qs`.
    let (out, stripped) = tc.add_context_tele(&delta_owned, |tc| {
        let self0 = tc.st.terms.def(Tier::Scratch, parent, &[]);
        strip(tc, &delta_owned, self0, t, psi, qs_owned)
    })?;

    // `let psp = permute perm ps'`
    if perm.picks().iter().any(|&i| i >= out.len()) {
        return crate::monad::base::impossible();
    }
    Ok((stripped, perm.permute(&out)))
}

/// The `strip` worker of [`strip_with_clause_patterns`].
///
/// Upstream's `strip` is recursive and conses its result; here it is a loop
/// with two work queues, because both lists are user-sized.
fn strip(
    tc: &mut Tc<'_>,
    delta: &Telescope,
    self0: TermId,
    t0: Type,
    ps0: Vec<NamedArg<a::Pattern>>,
    qs0: Vec<NamedArg<DeBruijnPattern>>,
) -> TCM<(Vec<NamedArg<a::Pattern>>, Vec<a::ProblemEq>)> {
    // `varArgInfo x = infos !! dbPatVarIndex x` where
    // `infos = reverse (map getArgInfo (telToList delta))`.
    let n_delta = delta.len();
    let var_arg_info = |tc: &mut Tc<'_>, i: u32| -> Option<ArgInfo> {
        let j = n_delta.checked_sub(i as usize + 1)?;
        let e = delta.entries.get(j)?;
        Some(tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone())
    };

    let mut out: Vec<NamedArg<a::Pattern>> = Vec::with_capacity(ps0.len());
    let mut stripped: Vec<a::ProblemEq> = Vec::new();
    let mut ps: std::collections::VecDeque<NamedArg<a::Pattern>> = ps0.into();
    let mut qs: std::collections::VecDeque<NamedArg<DeBruijnPattern>> = qs0.into();
    let mut t = t0;
    // `self`: the parent applied to the parent patterns stripped so far.
    // `projectTyped` needs it to type a field whose type mentions the record
    // value (issues #1546, #1710).
    let mut self_ = self0;

    loop {
        // Case: out of with-clause patterns.
        if ps.is_empty() {
            if qs.is_empty() {
                return Ok((out, stripped));
            }
            // Issue #1551: as the type develops, more implicits may be needed.
            let more = crate::rules::lhs::insert_implicit_patterns_t(
                tc,
                crate::rules::ExpandHidden::ExpandLast,
                Vec::new(),
                t,
            )?;
            if more.is_empty() {
                return crate::rules::type_error(tc, TypeError::TooFewPatternsInWithClause);
            }
            ps.extend(more);
            continue;
        }

        // Case: out of parent-clause patterns.  Only patterns *we* inserted
        // may be left over.
        if qs.is_empty() {
            if ps.iter().any(|p| !is_inserted_implicit(&p.thing.thing)) {
                return crate::rules::type_error(tc, TypeError::TooManyPatternsInWithClause);
            }
            return Ok((out, stripped));
        }

        let p0 = ps.pop_front().expect("non-empty");
        let q = qs.front().expect("non-empty").clone();

        // `A.AsP`: bind the name to the parent's term and carry on with the
        // pattern underneath.
        if let a::Pattern::AsP(asp) = &p0.thing.thing {
            let (dom, _) = crate::rules::must_be_pi(tc, t)?;
            let v = crate::rules::lhs::unify::pattern_to_term(tc, &q.thing.thing)?;
            let x = asp.name.clone();
            let inner = asp.pattern.clone();
            stripped.push(problem_eq(
                tc,
                a::Pattern::VarP(Box::new(x)),
                v,
                dom,
            ));
            ps.push_front(set_named_arg(&p0, inner));
            continue;
        }

        // `p <- (traverse . traverse) expandLitPattern p0`.
        //
        // # Deviation from the Haskell original: only against a `ConP` parent
        //
        // Upstream expands unconditionally, and can, because *its*
        // `checkLeftHandSide` also calls `expandLitPattern` before splitting
        // (`Rules/LHS.hs:224` and `:1062`), so a natural-number literal never
        // survives into a parent pattern: `f 0` has `qs = [ConP suc [ConP
        // zero]]`.  This port's `split_arg` dispatches on `A.LitP` directly and
        // produces `LitP 0`, so expanding here unconditionally would turn the
        // *matching* pair `LitP 0` / `A.LitP 0` into a mismatch.
        //
        // Expanding only where the parent is a constructor pattern keeps both
        // directions of Agda issue #152 working — `f 0 … f zero |` and
        // `g zero … g 0 |` — and the `LitP` arm below closes the other half by
        // contracting a `suc`/`zero` tower back to its literal.
        let p = if matches!(q.thing.thing, Pattern::ConP(..)) {
            let p_pat = expand_lit_pattern(tc, p0.thing.thing.clone())?;
            set_named_arg(&p0, p_pat)
        } else {
            p0.clone()
        };

        match q.thing.thing.clone() {
            // `With.hs:467-486`.
            Pattern::ProjP(o, d) => {
                use agda_syntax::abstract_syntax::name::IsProjP;
                let Some((o2, amb_p)) = p.thing.thing.is_proj_p() else {
                    return mismatch(tc);
                };
                // "We assume here that neither @o@ nor @o'@ can be
                // @ProjSystem@."  `when (o /= o') $ setCurrentRange p0 $
                // warning $ WithClauseProjectionFixityMismatch p0 o' q o`.
                if o != o2 {
                    use agda_syntax::position::HasRange;
                    let r = p0.thing.thing.range();
                    let range_of_p0 = r.clone();
                    let range = if matches!(r, agda_syntax::position::Range::None) {
                        tc.env.cold.range
                    } else {
                        tc.st.side.intern_range(r)
                    };
                    // `WithClauseProjectionFixityMismatch p0 o' q o`
                    // (`Pretty/Warning.hs:779`): `prettyA p0` (the with
                    // clause's pattern, in scope) and `prettyTCMPatterns [q]`
                    // (`ProjP _ q` is `"." ++ prettyShow q`,
                    // `TypeChecking/Pretty.hs:565`), under the live
                    // `CheckClause`.  Deferred, with no body, when no scope
                    // spells the projection.
                    let origin = |o: agda_syntax::common::ProjOrigin| match o {
                        agda_syntax::common::ProjOrigin::ProjPostfix => "a postfix projection",
                        _ => "a prefix projection",
                    };
                    let range = if matches!(range_of_p0, agda_syntax::position::Range::None) {
                        match tc.env_range() {
                            Ok(r) => tc.st.side.intern_range(r),
                            Err(_) => range,
                        }
                    } else {
                        range
                    };
                    let name = "WithClauseProjectionFixityMismatch";
                    let p0_text = crate::warning_pretty::printing_scope(tc, name).and_then(|scope| {
                        let alt = amb_p.get_ambiguous().into_iter().next()?;
                        let id = tc.st.terms.intern_qname(alt);
                        let n = crate::warning_pretty::qname_in_scope(tc, &scope, id)?;
                        Some(if o2 == agda_syntax::common::ProjOrigin::ProjPostfix { format!(".{n}") } else { n })
                    });
                    let q_text = crate::warning_pretty::printing_scope(tc, name)
                        .and_then(|scope| crate::warning_pretty::qname_in_scope(tc, &scope, d));
                    let message = p0_text.zip(q_text).map(|(p0t, qt)| {
                        format!(
                            "With clause pattern {p0t} is not an instance of its parent pattern .{qt} \
                             since the parent pattern is {} and the with clause pattern is {}",
                            origin(o),
                            origin(o2)
                        )
                    });
                    crate::warning_pretty::warn_in_clause(tc, name, range, message);
                }
                // "Andreas, 2016-12-28, issue #2360: We disambiguate the
                // projection in the with clause to the projection in the
                // parent clause."
                let d = crate::monad::signature::get_original_projection(tc, d);
                let found = amb_p.get_ambiguous().iter().any(|d2| {
                    let d2 = tc.st.terms.intern_qname(d2.clone());
                    proj_orig(tc, d2) == Some(d)
                });
                if !found {
                    return mismatch(tc);
                }
                // `t <- reduce t; (_, self1, t1) <- fromMaybe __IMPOSSIBLE__
                //   <$> projectTyped self t o d`
                let tr = crate::reduce::whnf_type(tc, t.term)?;
                let t_red = Type { sort: t.sort, term: *tr.value() };
                let Some((self1, t1)) =
                    crate::conversion::elims::project_typed(tc, self_, t_red, o, d)?
                else {
                    return crate::monad::base::impossible();
                };
                // "Andreas, 2016-01-21, issue #1791: The type of a field might
                // start with hidden quantifiers.  So we may have to insert
                // more implicit patterns here."
                let rest: Vec<NamedArg<a::Pattern>> = ps.drain(..).collect();
                let rest = crate::rules::lhs::insert_implicit_patterns_t(
                    tc,
                    crate::rules::ExpandHidden::ExpandLast,
                    rest,
                    t1,
                )?;
                ps = rest.into();
                self_ = self1;
                t = t1;
                qs.pop_front();
            }
            Pattern::DefP(..) => {
                return Err(TCErr::NotImplemented(
                    "with-clause over a defined (higher-inductive) parent pattern",
                ))
            }
            // `IApplyP _ _ _ x -> (setVarArgInfo x p :) <$> recurse (var
            // (dbPatVarIndex x))` (`With.hs:498`): an interval variable is
            // kept as it is written; `recurse` eliminates the path.
            Pattern::IApplyP(_, _, _, x) => {
                let info = var_arg_info(tc, x.index);
                let p = set_var_arg_info(&info, &p);
                out.push(p);
                let v = tc.st.terms.var(Tier::Scratch, x.index, &[]);
                (self_, t) = recurse(tc, self_, t, v)?;
                qs.pop_front();
            }

            Pattern::VarP(_, x) => {
                // "We can safely strip dots from variables.  The unifier will
                // put them back when required."
                let kept = match &p.thing.thing {
                    a::Pattern::DotP(d) => {
                        match a::views::un_scope(d.expr.clone()) {
                            a::Expr::Var(y) => Some(a::Pattern::VarP(Box::new(
                                a::mk_bind_name((*y).clone()),
                            ))),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                let p = match kept {
                    Some(q2) => set_named_arg(&p, q2),
                    None => p,
                };
                let info = var_arg_info(tc, x.index);
                let p = set_var_arg_info(&info, &p);
                out.push(p);
                let v = tc.st.terms.var(Tier::Scratch, x.index, &[]);
                (self_, t) = recurse(tc, self_, t, v)?;
                qs.pop_front();
            }

            Pattern::DotP(i, v) => {
                let (dom, _) = crate::rules::must_be_pi(tc, t)?;
                stripped.push(problem_eq(tc, p.thing.thing.clone(), v, dom));
                let is_pat_o_var = matches!(
                    tc.st.terms.pattern_info(i).origin,
                    crate::syntax_internal::PatOrigin::PatOVar(_)
                );
                let keep = match tc.st.terms.view(v) {
                    Term::Var(x, es)
                        if is_pat_o_var
                            && tc.st.terms.elims(Tier::of(v.raw()), es).is_empty() =>
                    {
                        Some(x)
                    }
                    _ => None,
                };
                match keep {
                    Some(x) => {
                        out.push(p);
                        let vx = tc.st.terms.var(Tier::Scratch, x, &[]);
                        (self_, t) = recurse(tc, self_, t, vx)?;
                    }
                    None => {
                        out.push(make_wild_p(&p));
                        (self_, t) = recurse(tc, self_, t, v)?;
                    }
                }
                qs.pop_front();
            }

            Pattern::LitP(_, lit) => {
                let matches = match &p.thing.thing {
                    a::Pattern::LitP(lp) => *tc.st.terms.literal(lit) == lp.literal,
                    a::Pattern::WildP(_) => true,
                    a::Pattern::PatternSynP(_) => {
                        return Err(TCErr::NotImplemented(
                            "pattern synonym in a with-clause that survived the scope checker",
                        ))
                    }
                    // The other half of `expandLitPattern`: the user wrote
                    // `zero`/`suc n` where the parent's pattern is the literal.
                    // Contracting is the same test as expanding and needs no
                    // pattern equality on abstract syntax.
                    con @ a::Pattern::ConP(_) => {
                        let want = match &*tc.st.terms.literal(lit) {
                            agda_syntax::literal::Literal::LitNat(n) => u32::try_from(n.clone()).ok(),
                            _ => None,
                        };
                        let con = con.clone();
                        match (want, nat_of_con_pattern(tc, &con)) {
                            (Some(a), Some(b)) => a == b,
                            _ => false,
                        }
                    }
                    _ => false,
                };
                if !matches {
                    return mismatch(tc);
                }
                let v = tc.st.terms.lit(Tier::Scratch, lit);
                (self_, t) = recurse(tc, self_, t, v)?;
                qs.pop_front();
            }

            Pattern::ConP(c, cpi, qs_sub) => {
                let (dom, b) = crate::rules::must_be_pi(tc, t)?;
                let a = crate::rules::term::dom_type(tc, dom);
                // "The type of the current pattern is a datatype."
                let Some((d, us)) = data_head(tc, a)? else {
                    return Err(TCErr::NotImplemented(
                        "with-clause over a constructor pattern at a non-`data` type \
                         (TypeChecking/With.hs strip)",
                    ));
                };

                // Which subpatterns to continue with.
                let sub_ps: Vec<NamedArg<a::Pattern>> = match &p.thing.thing {
                    // Issue #1606/#2998: a record (or, since Jesper's change,
                    // a data) constructor pattern may be replaced by a dot
                    // pattern or by a variable.  Both `tell` a `ProblemEq`,
                    // which `rules/def.rs` refuses (see `check_clause`), so
                    // they are carried through faithfully and rejected there
                    // rather than silently accepted here.
                    a::Pattern::DotP(dp) => {
                        let v = crate::rules::lhs::unify::pattern_to_term(tc, &q.thing.thing)?;
                        stripped.push(problem_eq(tc, p.thing.thing.clone(), v, dom));
                        // "If dot-pattern is an application of the
                        // constructor, try to preserve the arguments":
                        //
                        //     case appView e of
                        //       Application (A.Con cs') es -> do
                        //         unlessM (liftTCM $ c `elemConForms` cs') mismatch
                        //         return $ (map . fmap . fmap) (A.DotP r) es
                        //       _  -> return $ map (unnamed (A.WildP empty) <$) qs'
                        //
                        // (`TypeChecking/With.hs:533-538`).  Each argument is a
                        // dot pattern of its own, so a `ProblemEq` of its own
                        // further down (`test/Succeed/Issue4079`).
                        let view = agda_syntax::abstract_syntax::views::app_view(dp.expr.clone());
                        match &view.head {
                            a::Expr::Con(cs) => {
                                if !elem_con_forms(tc, c, cs) {
                                    return mismatch(tc);
                                }
                                view.args
                                    .into_iter()
                                    .map(|arg| {
                                        let e = arg.thing.thing;
                                        let dot = a::Pattern::DotP(Box::new(a::pat::DotP { info: dp.info.clone(), expr: e }));
                                        Arg::new(arg.info, agda_syntax::common::Named::new(arg.thing.name, dot))
                                    })
                                    .collect()
                            }
                            _ => wildcards_like(&qs_sub),
                        }
                    }
                    a::Pattern::VarP(_) => {
                        let v = crate::rules::lhs::unify::pattern_to_term(tc, &q.thing.thing)?;
                        stripped.push(problem_eq(tc, p.thing.thing.clone(), v, dom));
                        wildcards_like(&qs_sub)
                    }
                    // Issue #2363: `_` stands for the parent pattern.
                    a::Pattern::WildP(_) => wildcards_like(&qs_sub),
                    a::Pattern::ConP(cp) => {
                        if !elem_con_forms(tc, c, &cp.name) {
                            return mismatch(tc);
                        }
                        cp.args.to_vec()
                    }
                    // ```haskell
                    // A.RecP _ _ fs -> caseMaybeM (liftTCM $ isRecord d) mismatch $ \ def -> do
                    //   ps' <- liftTCM $ insertMissingFieldsFail ConORec d (const $ A.WildP empty) fs
                    //     (map argFromDom $ recordFieldNames def)
                    //   stripConP d us b c ConORec qs' ps'
                    // ```
                    //
                    // (`TypeChecking/With.hs:567`.)  Upstream hands
                    // `stripConP` the origin `ConORec`; it only decorates the
                    // `Con` that `strip_con_p` builds, which conversion
                    // ignores, so the parent's origin is kept as for `ConP`.
                    a::Pattern::RecP(rp) => {
                        if !matches!(
                            crate::opacity::visible_defn(tc.st, &tc.env, d),
                            Some(Defn::Record(_))
                        ) {
                            return mismatch(tc);
                        }
                        crate::rules::lhs::insert_missing_fields_pat(tc, d, &rp.fields)?
                    }
                    a::Pattern::PatternSynP(_) => {
                        return Err(TCErr::NotImplemented(
                            "pattern synonym in a with-clause that survived the scope checker",
                        ))
                    }
                    _ => return mismatch(tc),
                };

                let (self2, t2, psi) =
                    strip_con_p(tc, &us, self_, b, c, *cpi, &qs_sub, sub_ps, &ps)?;
                self_ = self2;
                t = t2;
                ps = psi.into();
                qs.pop_front();
                for (k, sub) in qs_sub.into_vec().into_iter().enumerate() {
                    qs.insert(k, sub);
                }
                let _ = d;
            }
        }
    }
}

/// `setVarArgInfo x p = setOrigin (getOrigin p) (setArgInfo (varArgInfo x) p)`.
///
/// "We need to get the correct hiding from the lhs context.  The unifier may
/// have moved binding sites around so we can't trust the hiding of the parent
/// pattern variables.  We should preserve the origin though."
fn set_var_arg_info(info: &Option<ArgInfo>, p: &NamedArg<a::Pattern>) -> NamedArg<a::Pattern> {
    let Some(info) = info else { return p.clone() };
    let mut out = p.clone();
    let origin = out.info.origin;
    out.info = info.clone();
    out.info.origin = origin;
    out
}

/// One step of `recurse` (`With.hs:599`): `self `applyE` e` and `absApp b v`.
///
/// ```haskell
/// recurse v = do
///   let piOrPathApplyM t v = do
///         (TelV tel t', bs) <- telViewUpToPathBoundary' 1 t
///         unless (size tel == 1) $ __IMPOSSIBLE__
///         return (teleElims tel bs, subst 0 v t')
/// ```
///
/// A `Pi` takes the plain path below.  A path type `PathP A x y` is
/// eliminated by `IApply x y v` and leaves `A v`.  (Upstream applies `self` to
/// `teleElims tel bs`, i.e. to the telescope's own `var 0`; `v` is used here,
/// as for a `Pi`.)  Anything else is [`crate::rules::must_be_pi`]'s error.
fn recurse(tc: &mut Tc<'_>, self_: TermId, t: Type, v: TermId) -> TCM<(TermId, Type)> {
    let head = crate::reduce::whnf(tc, t.term)?.ignore();
    if !matches!(tc.st.terms.view(head), Term::Pi(..)) {
        let (tel, t1, bs) = crate::rules::lhs::tel_view_up_to_path_boundary(tc, 1, t)?;
        if let (1, [(_, x, y)]) = (tel.len(), bs.as_slice()) {
            // `x`, `y` and `t1` are under the telescope's one binder.
            let rho = crate::substitute::singleton_s(&mut tc.st.terms, v);
            let x = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, *x);
            let y = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, *y);
            let self1 = crate::substitute::apply_elims(
                &mut tc.st.terms,
                Tier::Scratch,
                self_,
                &[Elim::IApply(x, y, v)],
            );
            let t1 = apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, t1);
            return Ok((self1, t1));
        }
    }
    let (dom, b) = crate::rules::must_be_pi(tc, t)?;
    // `strip (self `applyE` e) t' ps qs` where `e = teleElims tel bs` is one
    // `Apply` carrying the domain's `ArgInfo`.
    let info = tc.st.terms.dom(dom).info;
    let self1 = crate::substitute::apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        self_,
        &[Elim::Apply(info, v)],
    );
    let t1 = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, b, v);
    Ok((self1, t1))
}

/// Build an [`a::ProblemEq`].
///
/// The two handles stay on the scratch tier: a stripped pattern is read only
/// by `checkClauseLHS` (and rewritten by `rules::def`'s `update_rhs`), both
/// inside the same declaration, so nothing here outlives the tier.
fn problem_eq(_tc: &mut Tc<'_>, p: a::Pattern, v: TermId, dom: DomId) -> a::ProblemEq {
    a::ProblemEq {
        in_pat: p,
        inst: a::InternalTermId(std::num::NonZeroU32::new(v.raw()).expect("a term handle")),
        ty: a::InternalDomId(dom.0),
    }
}

/// `map (unnamed (A.WildP empty) <$) qs'`: one inserted wildcard per
/// subpattern, keeping the argument info.
fn wildcards_like(qs: &[NamedArg<DeBruijnPattern>]) -> Vec<NamedArg<a::Pattern>> {
    qs.iter()
        .map(|q| {
            Arg::new(
                q.info.clone(),
                unnamed(a::Pattern::WildP(Box::new(agda_syntax::info::pat_no_range()))),
            )
        })
        .collect()
}

/// `isDataOrRecordType`-lite: the head `Def` of a type, with all its arguments.
fn data_head(tc: &mut Tc<'_>, a: Type) -> TCM<Option<(QNameId, Vec<(crate::syntax_internal::ArgInfoId, TermId)>)>> {
    let b = crate::reduce::whnf(tc, a.term)?;
    let head = b.ignore();
    let Term::Def(d, es) = tc.st.terms.view(head) else {
        return Ok(None);
    };
    let es: Vec<Elim> = tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
    let Some(args) = crate::conversion::all_apply_elims(&es) else {
        return Ok(None);
    };
    Ok(Some((d, args)))
}

/// `elemConForms c cs` (`TypeChecking/With.hs:662`): is the parent's
/// constructor one of the disambiguations of the with-clause's?
fn elem_con_forms(
    tc: &mut Tc<'_>,
    c: crate::syntax_internal::ConHeadId,
    cs: &a::name::AmbiguousQName,
) -> bool {
    for q in cs.get_ambiguous().iter() {
        let qid = tc.st.terms.intern_qname(q.clone());
        let Some(def) = tc.st.def_id(qid).and_then(|i| tc.st.definition(i)) else {
            continue;
        };
        if let Defn::Constructor(cd) = &def.the_def {
            if cd.src_con == c {
                return true;
            }
        }
    }
    false
}

/// `stripConP` (`TypeChecking/With.hs:619`): descend into a constructor
/// pattern, returning the type the remaining patterns eliminate and the
/// with-clause patterns to continue with.
#[allow(clippy::too_many_arguments)]
fn strip_con_p(
    tc: &mut Tc<'_>,
    us: &[(crate::syntax_internal::ArgInfoId, TermId)],
    self_: TermId,
    b: Abs<Type>,
    c: crate::syntax_internal::ConHeadId,
    ci: crate::syntax_internal::ConPatternInfo,
    qs_sub: &[NamedArg<DeBruijnPattern>],
    sub_ps: Vec<NamedArg<a::Pattern>>,
    rest: &std::collections::VecDeque<NamedArg<a::Pattern>>,
) -> TCM<(TermId, Type, Vec<NamedArg<a::Pattern>>)> {
    let cname = tc.st.terms.con_head(c).name;
    let Some((np, ct)) = tc
        .st
        .def_id(cname)
        .and_then(|i| tc.st.definition(i))
        .and_then(|d| match &d.the_def {
            Defn::Constructor(cd) => Some((cd.n_pars as usize, d.ty.get())),
            _ => None,
        })
    else {
        return Err(TCErr::NotImplemented(
            "with-clause over a constructor with no signature entry",
        ));
    };

    // `ct' = ct `piApply` take np us`
    let pars: Vec<TermId> = us.iter().take(np).map(|(_, u)| *u).collect();
    if pars.len() < np {
        return crate::monad::base::impossible();
    }
    let Some(ct2) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, ct, &pars) else {
        return crate::monad::base::impossible();
    };
    // `TelV tel' _ <- liftTCM $ telViewPath ct'`: a path constructor's
    // interval arguments are arguments too (`comm x y xs i`), and the parent
    // pattern has a sub-pattern for each.  Reading only the `Pi`s left the
    // telescope short, and `Cubical.HITs.FiniteMultiset.Properties`'s
    // `remove1 a (comm x y xs i) with …` failed
    // `[WrongNumberOfConstructorArguments]`.
    let (tel2, _, _) = crate::rules::lhs::tel_view_up_to_path_boundary(tc, usize::MAX, ct2)?;

    // `v = Con c ci [Apply (Arg info (var i)) | (i, Arg info _) <- zip (downFrom (size qs')) qs']`
    let n = qs_sub.len();
    let mut es: Vec<Elim> = Vec::with_capacity(n);
    for (k, sub) in qs_sub.iter().enumerate() {
        let info = tc.st.terms.intern_arg_info(sub.info.clone());
        let v = tc.st.terms.var(Tier::Scratch, (n - 1 - k) as u32, &[]);
        es.push(Elim::Apply(info, v));
    }
    let con_info = if ci.record {
        common::ConOrigin::ConORec
    } else {
        common::ConOrigin::ConOCon
    };
    let v = tc.st.terms.con(Tier::Scratch, c, con_info, &es);

    // `t' = tel' `abstract` absApp (raise (size tel') b) v`
    let ntel = tel2.len() as u32;
    // `raise` on an `Abs` acts *under* the binder: the bound variable stays
    // variable 0 and only the free ones move.  Raising the body directly (as
    // this did) also moved the bound variable, so `absApp` then substituted
    // into nothing and left `E @k` where `E (c xs)` was meant -- invisible
    // while a parent's constructor patterns sat at non-dependent positions,
    // and an `IllTypedPatternAfterWithAbstraction` on `Succeed/Issue2313` once
    // the unifier's patternBindingForcedVars put a constructor pattern at a
    // dependent one (`∀ {d} → E d → …`).  A `NoAbs` body lives outside the
    // binder and is raised as is.
    let b_raised = Abs {
        name: b.name,
        kind: b.kind,
        body: {
            let rho = raise_s(&mut tc.st.terms, ntel);
            let rho = if b.is_no_abs() {
                rho
            } else {
                crate::substitute::lift_s(&mut tc.st.terms, 1, rho)
            };
            apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.body)
        },
    };
    let inner = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, b_raised, v);
    let t2 = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel2, inner);
    // `self' = tel' `abstract` apply1 (raise (size tel') self) v` (issue
    // #1546).  `apply1` is `defaultArg`, visible, as upstream; the lambdas
    // are beta-reduced away again by `recurse` on the subpatterns.
    let self_raised = raise(&mut tc.st.terms, Tier::Scratch, ntel, self_);
    let vis = tc.st.terms.intern_arg_info(common::default_arg_info());
    let self_app = crate::substitute::apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        self_raised,
        &[Elim::Apply(vis, v)],
    );
    let self2 = crate::telescope::tele_lam(&mut tc.st.terms, Tier::Scratch, &tel2, self_app);

    // `psi' <- insertImplicitPatterns ExpandLast ps' tel'`, then the arity
    // check, then `insertImplicitPatternsT ExpandLast (psi' ++ ps) t'`.
    let dummy = crate::rules::lhs::dummy_type(tc);
    let tel_ty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel2, dummy);
    let psi2 = crate::rules::lhs::insert_implicit_patterns_t(
        tc,
        crate::rules::ExpandHidden::ExpandLast,
        sub_ps,
        tel_ty,
    )?;
    if psi2.len() != tel2.len() {
        return crate::rules::type_error(
            tc,
            TypeError::WrongNumberOfConstructorArguments(cname),
        );
    }
    let mut all = psi2;
    all.extend(rest.iter().cloned());
    let psi = crate::rules::lhs::insert_implicit_patterns_t(
        tc,
        crate::rules::ExpandHidden::ExpandLast,
        all,
        t2,
    )?;
    Ok((self2, t2, psi))
}

/* -------------------------------------------------------------------------- */
/* buildWithFunction                                                          */
/* -------------------------------------------------------------------------- */

/// Everything [`build_with_function`] needs that does not change from clause
/// to clause.
///
/// Upstream these are the arguments of `buildWithFunction`, shared by its
/// `where`-bound `buildWithClause`.  Rust has no `where`-closure over eleven
/// arguments, so they are a struct.
pub struct BuildWith<'a> {
    /// `cxtNames`: the names of the parent's module parameters.
    pub cxt_names: &'a [a::name::Name],
    /// `f`: the parent function, the initial `self` of `strip`.
    pub parent: QNameId,
    /// `aux`: the with-function's name.
    pub aux: &'a a::name::QName,
    /// `t`: the parent's top-level type.
    pub t: Type,
    /// `Δ`: the context of the parent's patterns.
    pub delta: &'a Telescope,
    /// `qs`: the parent's internal patterns.
    pub qs: &'a [NamedArg<DeBruijnPattern>],
    /// `npars`: how many of `qs` are module parameters.
    pub npars: usize,
    /// `withSub`: `Δ₁ ws Δ₂ ⊢ withSub : Δ′`.
    pub with_sub: crate::syntax_internal::SubstId,
    /// `perm`: the final permutation.
    pub perm: Permutation,
    /// `n1`: `size Δ₁`.
    pub n1: usize,
    /// `n`: the number of with-patterns this round consumes.
    pub n: usize,
}

/// `buildWithFunction` (`TypeChecking/With.hs:231`): the with-clauses,
/// flattened with respect to the parent's patterns.
pub fn build_with_function(
    tc: &mut Tc<'_>,
    bw: &BuildWith<'_>,
    cs: Vec<a::SpineClause>,
) -> TCM<Vec<a::SpineClause>> {
    let mut out = Vec::with_capacity(cs.len());
    for c in cs {
        out.push(build_with_clause(tc, bw, c)?);
    }
    Ok(out)
}

/// `buildWithClause`.
fn build_with_clause(
    tc: &mut Tc<'_>,
    bw: &BuildWith<'_>,
    c: a::SpineClause,
) -> TCM<a::SpineClause> {
    let all_ps: Vec<NamedArg<a::Pattern>> = c.lhs.pats.to_vec();
    let (ps, wps) = a::pattern::split_off_trailing_with_patterns(all_ps);
    let take = bw.n.min(wps.len());
    let (wps0, wps1) = wps.split_at(take);

    // Agda issue #7759: "if the lhs is just an ellipsis, we can slip through
    // the cracks", so the count is enforced here as well as in the collector.
    if wps0.len() < bw.n {
        // `setCurrentRange lhs`.
        let r = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(&c.lhs));
        return tc.trace_range(r, |tc| crate::rules::type_error(tc, TypeError::TooFewPatternsInWithClause));
    }

    // `ps0 = map (updateNamedArg fromWithP) wps0`
    let mut ps0: Vec<NamedArg<a::Pattern>> = Vec::with_capacity(wps0.len());
    for w in wps0 {
        let a::Pattern::WithP(p) = &w.thing.thing else {
            // `splitOffTrailingWithPatterns` only ever hands back `WithP`s.
            return crate::monad::base::impossible();
        };
        ps0.push(set_named_arg(w, p.pattern.clone()));
    }

    let (stripped, ps2) = strip_with_clause_patterns(
        tc,
        bw.cxt_names,
        bw.parent,
        bw.t,
        bw.delta,
        bw.qs,
        bw.npars,
        &bw.perm,
        ps,
    )?;

    let rhs = build_rhs(tc, bw, &stripped, c.rhs)?;

    if bw.n1 > ps2.len() {
        return crate::monad::base::impossible();
    }
    let (ps1, ps2b) = ps2.split_at(bw.n1);
    let mut pats: Vec<NamedArg<a::Pattern>> =
        Vec::with_capacity(ps2.len() + ps0.len() + wps1.len());
    pats.extend_from_slice(ps1);
    pats.extend(ps0);
    pats.extend_from_slice(ps2b);
    pats.extend_from_slice(wps1);

    let mut spats: Vec<a::ProblemEq> = c.stripped_pats.to_vec();
    spats.extend(stripped);

    Ok(a::SpineClause {
        lhs: a::SpineLHS {
            info: c.lhs.info,
            def_name: bw.aux.clone(),
            pats: pats.into_boxed_slice(),
        },
        stripped_pats: spats.into_boxed_slice(),
        rhs,
        where_decls: c.where_decls,
        catchall: c.catchall,
    })
}

/// `buildRHS`.
fn build_rhs(
    tc: &mut Tc<'_>,
    bw: &BuildWith<'_>,
    stripped1: &[a::ProblemEq],
    rhs: a::RHS,
) -> TCM<a::RHS> {
    match rhs {
        a::RHS::RHS(_) | a::RHS::AbsurdRHS => Ok(rhs),
        a::RHS::WithRHS(w) => {
            let w = *w;
            let mut cs = Vec::with_capacity(w.clauses.len());
            for c in w.clauses.into_iter() {
                // `(A.spineToLhs . permuteNamedDots) <.> buildWithClause . A.lhsToSpine`
                let spine = a::pattern::clause_to_spine(c);
                let built = build_with_clause(tc, bw, spine)?;
                let built = permute_named_dots(tc, bw.with_sub, built)?;
                cs.push(a::pattern::spine_to_clause(built));
            }
            let Some(cs) = agda_utils::List1::from_vec(cs) else {
                return crate::monad::base::impossible();
            };
            Ok(a::RHS::WithRHS(Box::new(a::rhs::WithRHS {
                name: w.name,
                exprs: w.exprs,
                clauses: cs,
            })))
        }
        a::RHS::RewriteRHS(r) => {
            let mut r = *r;
            let mut spats: Vec<a::ProblemEq> = stripped1.to_vec();
            spats.extend(r.stripped_pats.to_vec());
            let spats = apply_subst_problem_eqs(tc, bw.with_sub, spats)?;
            let inner = build_rhs(tc, bw, &[], r.rhs)?;
            r.stripped_pats = spats.into_boxed_slice();
            r.rhs = inner;
            Ok(a::RHS::RewriteRHS(Box::new(r)))
        }
    }
}

/// `permuteNamedDots`: the stripped patterns of a *nested* with-clause live in
/// the context of the innermost parent clause, so they have to be moved across
/// `withSub` when the recursion goes one level down.
fn permute_named_dots(
    tc: &mut Tc<'_>,
    rho: crate::syntax_internal::SubstId,
    c: a::SpineClause,
) -> TCM<a::SpineClause> {
    let spats = apply_subst_problem_eqs(tc, rho, c.stripped_pats.to_vec())?;
    Ok(a::SpineClause {
        stripped_pats: spats.into_boxed_slice(),
        ..c
    })
}

/// `applySubst withSub` on a list of stripped patterns.
///
/// A stripped pattern is a `ProblemEq` whose term and domain are *internal*
/// syntax, carried through the abstract syntax as opaque 4-byte handles, so the
/// substitution is the ordinary one on a `Term` and a `Dom Type`; the abstract
/// pattern has no de Bruijn indices in it and is left alone.  That is upstream's
/// `applySubst rho (ProblemEq p v a) = ProblemEq p (applySubst rho v)
/// (applySubst rho a)`.
///
/// The result still has to be re-checked before it can be believed — with-
/// abstraction can change the type of a variable, so a pattern that was well
/// typed in the parent need not be in the with-clause.  That is Agda issue
/// #2998, and the re-check is `recheckStrippedWithPattern`, i.e.
/// [`crate::check_internal::check_internal`]; it happens in
/// [`crate::rules::lhs::check_left_hand_side`], where upstream does it.  These
/// handles are minted on the **scratch** tier, which is where the terms they
/// came from live.
fn apply_subst_problem_eqs(
    tc: &mut Tc<'_>,
    rho: crate::syntax_internal::SubstId,
    eqs: Vec<a::ProblemEq>,
) -> TCM<Vec<a::ProblemEq>> {
    if eqs.is_empty() {
        return Ok(eqs);
    }
    let mut out = Vec::with_capacity(eqs.len());
    for e in eqs {
        let v = TermId::from_abstract(e.inst);
        let d = crate::syntax_internal::DomId::from_abstract(e.ty);
        let v2 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v);
        let d2 = crate::substitute::apply_subst_dom(&mut tc.st.terms, Tier::Scratch, rho, d);
        out.push(problem_eq(tc, e.in_pat, v2, d2));
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax_internal::{ArgInfoId, Dom, NamedNameId, SortId, TeleEntry};
    use agda_utils::Symbol;

    struct Fix {
        t: Terms,
        info: ArgInfoId,
        set0: SortId,
        set_term: TermId,
    }

    fn fix() -> Fix {
        let mut t = Terms::new();
        let info = t.intern_arg_info(common::default_arg_info());
        let l = t.closed_level(Tier::Persistent, 0);
        let set0 = t.univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l);
        let set_term = t.sort_term(Tier::Persistent, set0);
        Fix {
            t,
            info,
            set0,
            set_term,
        }
    }

    impl Fix {
        fn dom(&mut self, value: TermId) -> DomId {
            let d = Dom {
                info: self.info,
                name: NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(self.set0),
                value,
            };
            self.t.alloc_dom(Tier::Scratch, d)
        }

        /// A telescope whose entry `j` has type `doms[j]`, stated under
        /// entries `0..j-1` (the un-flattened convention).
        fn tele(&mut self, doms: &[TermId]) -> Telescope {
            Tele {
                entries: doms
                    .iter()
                    .enumerate()
                    .map(|(j, &u)| TeleEntry {
                        name: Symbol::from_index(j as u32),
                        dom: self.dom(u),
                    })
                    .collect(),
            }
        }

        fn ty(&self, term: TermId) -> Type {
            Type {
                sort: self.set0,
                term,
            }
        }
    }

    /// `splitTelescope` on the telescope `(a : Set) (b : Set) (c : b)`, asked
    /// for the variables of `b` alone.
    ///
    /// `b` is index 1 and `c` is index 0.  `varDependencies {1}` is `{1}` — a
    /// variable depends on its own type's variables, and `Set` has none — so
    /// the first part is `(b : Set)` and the second is `(a : Set) (c : b)`,
    /// and the permutation is not the identity.
    #[test]
    fn split_telescope_puts_the_dependencies_first() {
        let mut f = fix();
        let s = f.set_term;
        let v0 = f.t.var(Tier::Scratch, 0, &[]);
        // Entry 0 = a : Set, entry 1 = b : Set, entry 2 = c : b (= var 0 under
        // the two preceding binders).
        let tel = f.tele(&[s, s, v0]);
        let fv: BTreeSet<u32> = [1u32].into_iter().collect();
        let sp = split_telescope(&mut f.t, &fv, &tel);
        assert_eq!(sp.first.len(), 1, "Δ₁ is (b : Set)");
        assert_eq!(sp.second.len(), 2, "Δ₂ is (a : Set) (c : b)");
        // `perm` is on de Bruijn *levels*: position 1 (b) first, then 0 (a),
        // then 2 (c).
        assert_eq!(sp.perm.picks(), &[1, 0, 2]);
        assert_eq!(sp.perm.range(), 3);
    }

    /// Asking for a variable whose type mentions an earlier one pulls that one
    /// in too, so Δ₁ is closed under dependency — which is the invariant
    /// `withFunctionType` needs in order to quantify over it.
    #[test]
    fn split_telescope_closes_under_dependency() {
        let mut f = fix();
        let s = f.set_term;
        let v0 = f.t.var(Tier::Scratch, 0, &[]);
        // (a : Set) (b : a) (c : Set)
        let tel = f.tele(&[s, v0, s]);
        // `b` is index 1; its type mentions `a` (index 2).
        let fv: BTreeSet<u32> = [1u32].into_iter().collect();
        let sp = split_telescope(&mut f.t, &fv, &tel);
        assert_eq!(sp.first.len(), 2, "Δ₁ is (a : Set) (b : a)");
        assert_eq!(sp.second.len(), 1, "Δ₂ is (c : Set)");
        assert_eq!(sp.perm.picks(), &[0, 1, 2]);
    }

    /// `subst j u . absTerm j u == id`: abstracting a term out and putting it
    /// back is the identity.  That equation is what makes the parent's body
    /// `aux … v` have the type the parent's clause needs.
    #[test]
    fn abs_term_is_undone_by_substituting_the_abstracted_term_back() {
        let mut f = fix();
        // `u = Set`, `v = Pi (_ : Set) Set` — two occurrences of `u`.
        let u = f.set_term;
        let d = f.dom(u);
        let cod = Abs {
            name: Symbol::from_index(0),
            kind: AbsKind::NoAbs,
            body: f.ty(u),
        };
        let v = f.t.pi(Tier::Scratch, d, cod);

        let abstracted = abs_term(&mut f.t, 0, u, v);
        // Something really was abstracted: variable 0 is now free.
        assert!(f.t.loose(abstracted) > 0, "nothing was abstracted");

        let rho = crate::substitute::singleton_s(&mut f.t, u);
        let back = crate::substitute::apply_subst_term(&mut f.t, Tier::Scratch, rho, abstracted);
        assert!(equal_sy(&f.t, back, v), "abstraction did not round-trip");
    }

    /// `absTerm` shifts the variables at and above `j` and leaves the ones
    /// below alone, so a term that does not contain the abstracted subterm is
    /// simply weakened.
    #[test]
    fn abs_term_weakens_when_there_is_nothing_to_abstract() {
        let mut f = fix();
        let u = f.set_term;
        let v3 = f.t.var(Tier::Scratch, 3, &[]);
        let out = abs_term(&mut f.t, 0, u, v3);
        match f.t.term(out) {
            Term::Var(i, _) => assert_eq!(i, 4),
            other => panic!("expected a variable, got {other:?}"),
        }
    }

    /// `equalSy` is structural, not handle equality: two scratch nodes with
    /// the same shape are different `TermId`s (the scratch tier is not
    /// interned) and must still compare equal, or with-abstraction would find
    /// no occurrences at all.
    #[test]
    fn equal_sy_sees_through_two_identical_scratch_nodes() {
        let mut f = fix();
        let a = f.t.var(Tier::Scratch, 7, &[]);
        let b = f.t.var(Tier::Scratch, 7, &[]);
        let c = f.t.var(Tier::Scratch, 8, &[]);
        assert!(equal_sy(&f.t, a, b));
        assert!(!equal_sy(&f.t, a, c));
    }

    /// `countWithArgs` is one per ordinary with-expression; `countWithPats`
    /// is one per *visible* one, because a hidden `with` (Agda issue #500) has
    /// no with-pattern in the abstract syntax at all.
    #[test]
    fn hidden_with_expressions_contribute_an_argument_but_no_pattern() {
        let f = fix();
        let u = f.set_term;
        let ty = f.ty(u);
        let visible = Arg::new(
            common::default_arg_info(),
            (u, EqualityView::OtherType(ty)),
        );
        let mut hidden_info = common::default_arg_info();
        hidden_info.hiding = common::Hiding::Hidden;
        let hidden = Arg::new(hidden_info, (u, EqualityView::OtherType(ty)));
        let vtys = vec![visible, hidden];
        assert_eq!(count_with_args(&vtys), 2);
        assert_eq!(count_with_pats(&vtys), 1);
    }
}
