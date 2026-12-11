//! `instantiateFull` for the meta solver: replace every solved metavariable,
//! at every depth, by its solution.  No delta, no iota.
//!
//! # Why the solver needs it
//!
//! Upstream's `occursCheck` *returns a rewritten term*
//! (`MetaVars/Occurs.hs`, `instance Occurs Term`): every node it visits goes
//! through `unfoldB`, which under `NoUnfold` is `instantiate`, and a meta it
//! prunes is re-read through `instantiate (MetaV m' es)` before the check
//! restarts on it (`Occurs.hs:573-577`).  So the `v` that `assign` goes on to
//! test with `fvs `VarSet.isSubsetOf` boundVars` (`MetaVars.hs:1088`) and then
//! abstracts has no solved meta left in it — in particular none of the metas
//! the occurs check has just pruned.
//!
//! [`super::occurs::occurs_check`] deliberately returns its input unchanged
//! (see its module header: rebuilding on every path is the sharing hazard).
//! That is fine until a prune happens: `_X x := List (_Y x z)` with `z`
//! forbidden prunes `_Y := λ x _ → _Y' x`, but the term `assign` holds still
//! says `_Y x z`, so `z` is still free in it, the subset test fails, and the
//! constraint is postponed for ever — where upstream solves it.  This walk
//! is the missing half: it produces the term upstream's check would have
//! returned (modulo the `YesUnfold` reduct, which this port does not keep).
//!
//! # Deviation from the Haskell original
//!
//! Iterative, with an explicit frame stack (term depth is user-controlled),
//! and memoised on the node id, so a shared subterm is rebuilt once rather
//! than once per path — the same reason `Terms::promote` is memoised.  A node
//! none of whose children changed is returned as itself, so a term with no
//! solved meta in it costs a walk and no allocation.

use crate::monad::base::{Tc, TCM};
use crate::syntax_internal::{
    Abs, Dom, DomId, Elim, LevelId, PlusLevel, Sort, SortId, Term, TermId, Tier, Type,
};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy)]
enum Job {
    T(TermId),
    S(SortId),
    L(LevelId),
    D(DomId),
}

#[derive(Clone, Copy)]
enum Frame {
    Visit(Job),
    Build(Job),
    /// `orig` instantiated (at the head) to `inst`; its result is `inst`'s.
    AliasT(TermId, TermId),
    AliasS(SortId, SortId),
}

#[derive(Default)]
struct Memo {
    /// Run `etaOnce` on every rebuilt term node (`Reduce.hs:1629`'s
    /// `instantiate' >=> recurse >=> etaOnce`); see [`instantiate_full_eta_type`].
    eta: bool,
    /// Run `reduceProjectionLike` on every term node after instantiating it
    /// (the occurs check's rebuilt term, `Occurs.hs:491-504`); see
    /// [`reduce_projection_like_full`].
    pl: bool,
    t: FxHashMap<TermId, TermId>,
    s: FxHashMap<SortId, SortId>,
    l: FxHashMap<LevelId, LevelId>,
    d: FxHashMap<DomId, DomId>,
}

impl Memo {
    fn done(&self, j: Job) -> bool {
        match j {
            Job::T(t) => self.t.contains_key(&t),
            Job::S(s) => self.s.contains_key(&s),
            Job::L(l) => self.l.contains_key(&l),
            Job::D(d) => self.d.contains_key(&d),
        }
    }
    fn t(&self, t: TermId) -> TermId {
        self.t.get(&t).copied().unwrap_or(t)
    }
    fn s(&self, s: SortId) -> SortId {
        self.s.get(&s).copied().unwrap_or(s)
    }
    fn l(&self, l: LevelId) -> LevelId {
        self.l.get(&l).copied().unwrap_or(l)
    }
    fn d(&self, d: DomId) -> DomId {
        self.d.get(&d).copied().unwrap_or(d)
    }
    fn elim(&self, e: Elim) -> Elim {
        match e {
            Elim::Apply(i, u) => Elim::Apply(i, self.t(u)),
            Elim::Proj(o, f) => Elim::Proj(o, f),
            Elim::IApply(x, y, r) => Elim::IApply(self.t(x), self.t(y), self.t(r)),
        }
    }
}

fn push_elims(stack: &mut Vec<Frame>, es: &[Elim]) {
    for e in es {
        match *e {
            Elim::Apply(_, u) => stack.push(Frame::Visit(Job::T(u))),
            Elim::Proj(..) => {}
            Elim::IApply(x, y, r) => {
                stack.push(Frame::Visit(Job::T(x)));
                stack.push(Frame::Visit(Job::T(y)));
                stack.push(Frame::Visit(Job::T(r)));
            }
        }
    }
}

/// The term upstream's occurs check hands back (`instance Occurs Term`,
/// `MetaVars/Occurs.hs:489-504`, without unfolding): every node instantiated
/// (`unfoldB` under `NoUnfold`) and then put through `reduceProjectionLike`,
/// before its subterms are visited.  So no application of a projection-like
/// function to its principal argument survives in a meta solution:
/// `F ⟅ c ⟆`, for `_⟅_⟆ = F-ob`, is stored as `F .F-ob c`.
pub fn reduce_projection_like_full(tc: &mut Tc<'_>, root: TermId) -> TCM<TermId> {
    let mut memo = Memo {
        pl: true,
        ..Memo::default()
    };
    run(tc, &mut memo, Job::T(root))?;
    Ok(memo.t(root))
}

/// `instantiateFull` on a term.  The result is in the scratch tier wherever
/// it differs from the input.
pub fn instantiate_full(tc: &mut Tc<'_>, root: TermId) -> TCM<TermId> {
    let mut memo = Memo::default();
    run(tc, &mut memo, Job::T(root))?;
    Ok(memo.t(root))
}

/// `locallyTCState stInstantiateBlocking (const True) . instantiateFull`
/// (`instantiateBlockingFull`, `BasicOps.hs:659`; `prettyConstraint`,
/// `Pretty/Constraint.hs:34`): [`instantiate_full`] that also follows a
/// meta's twin and unfolds a `BlockedConst` (`Reduce.hs:221-228`).
pub fn instantiate_blocking_full(tc: &mut Tc<'_>, root: TermId) -> TCM<TermId> {
    use crate::monad::state::StateFlag::InstantiateBlocking;
    let old = tc.st.flag(InstantiateBlocking);
    tc.st.set_flag(InstantiateBlocking, true);
    let r = instantiate_full(tc, root);
    tc.st.set_flag(InstantiateBlocking, old);
    r
}

/// `instantiateFull` on a type: its term and its sort, sharing one memo.
pub fn instantiate_full_type(tc: &mut Tc<'_>, a: Type) -> TCM<Type> {
    let mut memo = Memo::default();
    run(tc, &mut memo, Job::T(a.term))?;
    run(tc, &mut memo, Job::S(a.sort))?;
    Ok(Type {
        sort: memo.s(a.sort),
        term: memo.t(a.term),
    })
}

/// Upstream's `instantiateFull` on a type, *including* the `etaOnce` its
/// `Term` instance ends in:
///
/// ```haskell
/// instance InstantiateFull Term where
///     instantiateFull' = instantiate' >=> recurse >=> etaOnce
/// ```
///
/// (`Reduce.hs:1629`).  [`instantiate_full`] leaves the eta half out (the
/// meta solver's callers want the term as written); this is for the sites
/// that port an `instantiateFull` whose eta-contraction is observable, e.g.
/// `isType_`'s `t0 <- instantiateFull =<< isType_ e` (`Rules/Term.hs:133`),
/// which turns `X (λ z → x (fst z , snd z))` into `X x` before any clause is
/// checked against it (`Succeed/EtaContractToMillerPattern`).
///
/// The contraction is `etaOnce` at every term node, bottom-up, after its
/// children: the order of upstream's `recurse >=> etaOnce`.  A node is visited
/// once per call (the memo), and one whose children did not change and which
/// does not contract is returned as itself.
pub fn instantiate_full_eta_type(tc: &mut Tc<'_>, a: Type) -> TCM<Type> {
    let mut memo = Memo {
        eta: true,
        ..Memo::default()
    };
    run(tc, &mut memo, Job::T(a.term))?;
    run(tc, &mut memo, Job::S(a.sort))?;
    Ok(Type {
        sort: memo.s(a.sort),
        term: memo.t(a.term),
    })
}

/// [`instantiate_full_eta_type`] on a term: upstream's `instantiateFull`
/// with its `etaOnce`, for the reflection primitives whose result is quoted
/// (`Unquote.hs:679`'s `process`, `tcReduce`), where the contraction is
/// observable: a meta solved to `λ a → Example a` quotes as `def Example []`.
pub fn instantiate_full_eta(tc: &mut Tc<'_>, root: TermId) -> TCM<TermId> {
    let mut memo = Memo {
        eta: true,
        ..Memo::default()
    };
    run(tc, &mut memo, Job::T(root))?;
    Ok(memo.t(root))
}

/// [`instantiate_full_eta_type`] on one telescope domain (`tel <-
/// instantiateFull tel`, `Rules/Term.hs:134`).
pub fn instantiate_full_eta_dom(tc: &mut Tc<'_>, d: DomId) -> TCM<DomId> {
    let mut memo = Memo {
        eta: true,
        ..Memo::default()
    };
    run(tc, &mut memo, Job::D(d))?;
    Ok(memo.d(d))
}

/// `instantiateFull` on each domain of a telescope, sharing one memo.
pub fn instantiate_full_tele(
    tc: &mut Tc<'_>,
    tel: &crate::syntax_internal::Telescope,
) -> TCM<crate::syntax_internal::Telescope> {
    tele_go(tc, Memo::default(), tel)
}

/// [`instantiate_full_tele`] with upstream's `etaOnce` (see
/// [`instantiate_full_eta_type`]).
pub fn instantiate_full_eta_tele(
    tc: &mut Tc<'_>,
    tel: &crate::syntax_internal::Telescope,
) -> TCM<crate::syntax_internal::Telescope> {
    tele_go(
        tc,
        Memo {
            eta: true,
            ..Memo::default()
        },
        tel,
    )
}

fn tele_go(
    tc: &mut Tc<'_>,
    mut memo: Memo,
    tel: &crate::syntax_internal::Telescope,
) -> TCM<crate::syntax_internal::Telescope> {
    let mut out = crate::syntax_internal::Telescope::empty();
    for e in &tel.entries {
        run(tc, &mut memo, Job::D(e.dom))?;
        out.entries.push(crate::syntax_internal::TeleEntry {
            name: e.name,
            dom: memo.d(e.dom),
        });
    }
    Ok(out)
}

fn run(tc: &mut Tc<'_>, memo: &mut Memo, root: Job) -> TCM<()> {
    let mut stack: Vec<Frame> = vec![Frame::Visit(root)];
    while let Some(f) = stack.pop() {
        match f {
            Frame::Visit(j) => {
                if memo.done(j) {
                    continue;
                }
                visit(tc, &mut stack, j, memo.pl)?;
            }
            Frame::AliasT(orig, inst) => {
                let r = memo.t(inst);
                memo.t.insert(orig, r);
            }
            Frame::AliasS(orig, inst) => {
                let r = memo.s(inst);
                memo.s.insert(orig, r);
            }
            Frame::Build(j) => build(tc, memo, j)?,
        }
    }
    Ok(())
}

/// First visit: follow a solved head meta, then schedule the children.
fn visit(tc: &mut Tc<'_>, stack: &mut Vec<Frame>, j: Job, pl: bool) -> TCM<()> {
    match j {
        Job::T(t) => {
            let mut t1 = crate::reduce::instantiate(tc, t)?;
            if pl {
                if let Some(r) = crate::projection_like::reduce_projection_like_step(tc, t1)? {
                    t1 = r;
                }
            }
            if t1 != t {
                stack.push(Frame::AliasT(t, t1));
                stack.push(Frame::Visit(Job::T(t1)));
                return Ok(());
            }
            stack.push(Frame::Build(j));
            match tc.st.terms.view(t) {
                Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::MetaV(..) => {
                    let es = tc.st.terms.spine(t).to_vec();
                    push_elims(stack, &es);
                }
                Term::Lam(_, b) => stack.push(Frame::Visit(Job::T(b.body))),
                Term::Pi(d, cod) => {
                    stack.push(Frame::Visit(Job::D(d)));
                    stack.push(Frame::Visit(Job::T(cod.body.term)));
                    stack.push(Frame::Visit(Job::S(cod.body.sort)));
                }
                Term::Sort(s) => stack.push(Frame::Visit(Job::S(s))),
                Term::Level(l) => stack.push(Frame::Visit(Job::L(l))),
                Term::DontCare(u) => stack.push(Frame::Visit(Job::T(u))),
                // A dummy carries nothing the checker may read.
                Term::Lit(_) | Term::Dummy(..) => {}
            }
        }
        Job::S(s) => {
            let s1 = crate::reduce::instantiate_sort(tc, s)?;
            if s1 != s {
                stack.push(Frame::AliasS(s, s1));
                stack.push(Frame::Visit(Job::S(s1)));
                return Ok(());
            }
            stack.push(Frame::Build(j));
            match tc.st.terms.view_sort(s) {
                Sort::Univ(_, l) => stack.push(Frame::Visit(Job::L(l))),
                Sort::PiSort(d, s1, cod) => {
                    stack.push(Frame::Visit(Job::D(d)));
                    stack.push(Frame::Visit(Job::S(s1)));
                    stack.push(Frame::Visit(Job::S(cod.body)));
                }
                Sort::FunSort(a, b) => {
                    stack.push(Frame::Visit(Job::S(a)));
                    stack.push(Frame::Visit(Job::S(b)));
                }
                Sort::UnivSort(a) => stack.push(Frame::Visit(Job::S(a))),
                Sort::MetaS(..) | Sort::DefS(..) => {
                    let es = tc.st.terms.view_sort_spine(s).to_vec();
                    push_elims(stack, &es);
                }
                Sort::Inf(..)
                | Sort::SizeUniv
                | Sort::LockUniv
                | Sort::LevelUniv
                | Sort::IntervalUniv
                | Sort::DummyS(_) => {}
            }
        }
        Job::L(l) => {
            stack.push(Frame::Build(j));
            for p in tc.st.terms.level_plus(l).to_vec() {
                stack.push(Frame::Visit(Job::T(p.atom)));
            }
        }
        Job::D(d) => {
            stack.push(Frame::Build(j));
            let dom: Dom = *tc.st.terms.dom(d);
            stack.push(Frame::Visit(Job::T(dom.value)));
            if let Some(s) = dom.sort {
                stack.push(Frame::Visit(Job::S(s)));
            }
            if let Some(v) = dom.tactic {
                stack.push(Frame::Visit(Job::T(v)));
            }
        }
    }
    Ok(())
}

/// Second visit: every child has a result; rebuild only if one changed.
fn build(tc: &mut Tc<'_>, memo: &mut Memo, j: Job) -> TCM<()> {
    let tier = Tier::Scratch;
    match j {
        Job::T(t) => {
            let terms = &mut tc.st.terms;
            let node = terms.view(t);
            let r = match node {
                Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::MetaV(..) => {
                    let es = terms.spine(t).to_vec();
                    let es2: Vec<Elim> = es.iter().map(|e| memo.elim(*e)).collect();
                    if es2 == es {
                        t
                    } else {
                        match node {
                            Term::Var(i, _) => terms.var(tier, i, &es2),
                            Term::Def(f, _) => terms.def(tier, f, &es2),
                            Term::Con(c, ci, _) => terms.con(tier, c, ci, &es2),
                            Term::MetaV(m, _) => terms.meta_v(tier, m, &es2),
                            _ => t,
                        }
                    }
                }
                Term::Lam(info, b) => {
                    let body = memo.t(b.body);
                    if body == b.body {
                        t
                    } else {
                        terms.lam(tier, info, Abs { body, ..b })
                    }
                }
                Term::Pi(d, cod) => {
                    let d2 = memo.d(d);
                    let body = Type {
                        sort: memo.s(cod.body.sort),
                        term: memo.t(cod.body.term),
                    };
                    if d2 == d && body.sort == cod.body.sort && body.term == cod.body.term {
                        t
                    } else {
                        terms.pi(tier, d2, Abs { body, ..cod })
                    }
                }
                Term::Sort(s) => {
                    let s2 = memo.s(s);
                    if s2 == s {
                        t
                    } else {
                        terms.sort_term(tier, s2)
                    }
                }
                Term::Level(l) => {
                    let l2 = memo.l(l);
                    if l2 == l {
                        t
                    } else {
                        // `Level l -> levelTm <$!> instantiateFull' l` (`Reduce.hs:1639`).
                        let v = crate::conversion::levels::view(terms, l2);
                        crate::conversion::levels::level_tm(terms, tier, &v)
                    }
                }
                Term::DontCare(u) => {
                    let u2 = memo.t(u);
                    if u2 == u {
                        t
                    } else {
                        terms.dont_care(tier, u2)
                    }
                }
                Term::Lit(_) | Term::Dummy(..) => t,
            };
            let r = if memo.eta {
                crate::reflection::eta::eta_once(tc, r)?
            } else {
                r
            };
            memo.t.insert(t, r);
        }
        Job::S(s) => {
            let terms = &mut tc.st.terms;
            let r = match terms.view_sort(s) {
                Sort::Univ(u, l) => {
                    let l2 = memo.l(l);
                    if l2 == l {
                        s
                    } else {
                        terms.univ_sort(tier, u, l2)
                    }
                }
                Sort::PiSort(d, s1, cod) => {
                    let (d2, s12, c2) = (memo.d(d), memo.s(s1), memo.s(cod.body));
                    if d2 == d && s12 == s1 && c2 == cod.body {
                        s
                    } else {
                        terms.pi_sort(tier, d2, s12, Abs { body: c2, ..cod })
                    }
                }
                Sort::FunSort(a, b) => {
                    let (a2, b2) = (memo.s(a), memo.s(b));
                    if a2 == a && b2 == b {
                        s
                    } else {
                        terms.fun_sort(tier, a2, b2)
                    }
                }
                Sort::UnivSort(a) => {
                    let a2 = memo.s(a);
                    if a2 == a {
                        s
                    } else {
                        terms.univ_sort_of(tier, a2)
                    }
                }
                node @ (Sort::MetaS(..) | Sort::DefS(..)) => {
                    let es = terms.view_sort_spine(s).to_vec();
                    let es2: Vec<Elim> = es.iter().map(|e| memo.elim(*e)).collect();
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
                Sort::Inf(..)
                | Sort::SizeUniv
                | Sort::LockUniv
                | Sort::LevelUniv
                | Sort::IntervalUniv
                | Sort::DummyS(_) => s,
            };
            memo.s.insert(s, r);
        }
        Job::L(l) => {
            let terms = &mut tc.st.terms;
            let lv = terms.level(l);
            let ps: Vec<PlusLevel> = terms.level_plus(l).to_vec();
            let ps2: Vec<PlusLevel> = ps
                .iter()
                .map(|p| PlusLevel {
                    n: p.n,
                    atom: memo.t(p.atom),
                })
                .collect();
            // `instantiateFull' (Max m as) = levelMax m <$> instantiateFull' as`
            // (`Reduce.hs:1647`, `instance InstantiateFull Level`): a summand whose
            // meta was solved to a `Level` node is flattened into the
            // maximum.  Rebuilt raw, `Set _l` with `_l := 0` stayed `Set (0)`
            // with a `Level (Max 0 [])` atom, which prints as `Set lzero`
            // where agda prints `Set` (`test/interaction/Issue3000`).
            let r = if ps2.iter().zip(&ps).all(|(a, b)| a.atom == b.atom) {
                l
            } else {
                crate::conversion::levels::level_max(terms, tier, lv.constant, &ps2)
            };
            memo.l.insert(l, r);
        }
        Job::D(d) => {
            let dom: Dom = *tc.st.terms.dom(d);
            let value = memo.t(dom.value);
            let sort = dom.sort.map(|s| memo.s(s));
            let tactic = dom.tactic.map(|v| memo.t(v));
            let r = if value == dom.value && sort == dom.sort && tactic == dom.tactic {
                d
            } else {
                tc.st.terms.alloc_dom(
                    tier,
                    Dom {
                        value,
                        sort,
                        tactic,
                        ..dom
                    },
                )
            };
            memo.d.insert(d, r);
        }
    }
    Ok(())
}
