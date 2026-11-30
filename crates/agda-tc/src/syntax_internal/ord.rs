//! Upstream's syntactic `Ord Term` (`TypeChecking/Substitute.hs:1652`), the
//! order `levelMax` sorts and merges summands by.
//!
//! # Why a level needs this and not `TermId` order
//!
//! `levelMax` (`Substitute.hs:1998`) canonicalises a level with
//! `MapS.fromListWith max` keyed by the atom, so its summands are ordered and
//! deduplicated by `Ord Term`/`Eq Term`.  Those instances are *syntactic but
//! not exact*: `Con x _ vs == Con x' _ vs'` ignores the `ConInfo`, a `Proj`
//! elimination ignores its `ProjOrigin`, `Abs` ignores the binder name, a
//! `Type` ignores its sort, and every `DontCare` (and every `Dummy`) is equal
//! to every other.
//!
//! The port used to sort summands by `TermId`.  On the hash-consed persistent
//! tier that is a *finer* equality than upstream's: `ℓ i1` with the `i1` the
//! user wrote (`ConOCon`) and `ℓ i1` with the `i1` that `primIMax φ i1`
//! reduced to (`ConOSystem`) are two ids.  `equalLevel`'s last case pairs the
//! summands of the two sides *positionally* (`Conversion.hs:1811`), so the
//! pairing is only right if equal atoms sort to the same position — and with
//! two ids for one atom, where each lands depended on which id was allocated
//! first.  That made the verdict depend on allocation order: loading an
//! import from an interface image instead of checking it allocates in another
//! order, so `Set (ℓ φ ⊔ ℓ i1)` = `Set (ℓ i1 ⊔ ℓ φ)` was accepted cold and
//! rejected warm (`[UnequalTypes]`, Cubical.Foundations.Equiv.Base).
//!
//! # Deviations, all towards a *finer* equality
//!
//! The order here has `Equal` exactly when the two terms are equal under
//! upstream's `Eq Term`, except where noted, and the exceptions only ever
//! answer "different" where upstream says "equal" — never the reverse.  A
//! finer equality merges fewer summands, which can only cost completeness
//! (an over-rejection), not soundness.  Each exception is a total order in
//! its own right (raw id order on a handle whose equality is id equality),
//! so the whole is still a total order, which `sort_by` requires.
//!
//! * A `Sort` inside an atom, a nested `Level` and a `Pi`'s domain compare
//!   structurally, as upstream's do, and never by handle: equal handles
//!   are equal terms, but equal terms need not share a handle (a scratch
//!   one, or one of another tier), and a handle order is an allocation
//!   order, which an image would record.  A domain compares every field
//!   upstream's `Eq Dom` does, which is at worst finer.
//! * `Abs` against `NoAbs` is ordered by the binder shape rather than by
//!   raising the `NoAbs` body (which needs `&mut Terms`).
//! * Names compare by `NameId`, upstream's `Ord QName`, and then by interned
//!   id (`name_order`), so they are equal exactly when their ids are.
//!   `ArgInfo`s compare by value, then by interned id (`arg_info_order`).
//!   Literals (`LitId`) compare by their interned id.  It is canonical
//!   (equal values have equal ids), so the *equality* is upstream's; only
//!   the *order* of literals is the session's interning order instead of
//!   upstream's.  Any total order will do for a
//!   comparison, as both sides are sorted in the same session; but a level's
//!   summands are written to images in this order, so an order that depends
//!   on what the session interned first makes an image depend on what else
//!   its run checked.
//!
//! Iterative: a worklist of pending pairs, popped in lexicographic
//! order, so an atom of any depth cannot overflow the stack.

use super::{AbsKind, DomId, Elim, LevelId, Sort, SortId, Term, TermId, Terms};
use std::cmp::Ordering;

/// One pending comparison.
#[derive(Clone, Copy)]
enum Job {
    Term(TermId, TermId),
    Elim(Elim, Elim),
    Sort(SortId, SortId),
    Level(LevelId, LevelId),
    Dom(DomId, DomId),
    /// The list-length tiebreak of `Ord [a]`, run after the common prefix.
    Len(usize, usize),
}

/// The worklist of a comparison, on the stack while it is short: one is
/// built per [`compare_term`] call, and `levelMax`'s sort makes several per
/// level built (a heap `Vec` here was the commonest allocation under level
/// substitution).
type JobStack = smallvec::SmallVec<[Job; 16]>;

/// The constructor rank of upstream's `Ord Term`: `Var < Def < Con < Lit <
/// Lam < Pi < Sort < Level < MetaV < DontCare < Dummy`.
fn rank(t: &Term) -> u8 {
    match t {
        Term::Var(..) => 0,
        Term::Def(..) => 1,
        Term::Con(..) => 2,
        Term::Lit(..) => 3,
        Term::Lam(..) => 4,
        Term::Pi(..) => 5,
        Term::Sort(..) => 6,
        Term::Level(..) => 7,
        Term::MetaV(..) => 8,
        Term::DontCare(..) => 9,
        Term::Dummy(..) => 10,
    }
}

fn elim_rank(e: &Elim) -> u8 {
    match e {
        Elim::Apply(..) => 0,
        Elim::Proj(..) => 1,
        Elim::IApply(..) => 2,
    }
}

fn abs_rank(k: AbsKind) -> u8 {
    match k {
        AbsKind::Abs => 0,
        AbsKind::NoAbs => 1,
    }
}

/// Two names in `Ord QName` order, upstream's `Ord NameId` (`(counter, module
/// hash)`), then by interned id: equal only when the ids are, as before, but
/// ordered by what the names are and not by when this state interned them.
/// Interning order depends on everything the state loaded or checked before,
/// and the order of a level's summands is written to an image: a `-j1` run
/// that checked a module after unrelated others wrote different bytes for it
/// than a run that checked it against its imports' images (TypeTopology:
/// `Factorial.Law`'s `ARENA_PLUS`).
fn name_order(terms: &Terms, f: super::QNameId, g: super::QNameId) -> Ordering {
    if f == g {
        return Ordering::Equal;
    }
    // A handle with no entry (a test fixture's bare id) orders by id.
    let key = |q| terms.qname_opt(q).map(|n| n.name.id);
    key(f).cmp(&key(g)).then(f.cmp(&g))
}

/// `Ord ArgInfo`, by value: the interned ids are canonical, so this is the
/// same equality as id equality, in an order that does not depend on which
/// `ArgInfo` the session happened to intern first.
fn arg_info_order(terms: &Terms, i: super::ArgInfoId, j: super::ArgInfoId) -> Ordering {
    if i == j {
        return Ordering::Equal;
    }
    terms.arg_info(i).cmp(terms.arg_info(j)).then(i.0.cmp(&j.0))
}

/// Push two elimination lists' elementwise comparison, then the length
/// tiebreak.
fn push_elims(work: &mut JobStack, xs: &[Elim], ys: &[Elim]) {
    work.push(Job::Len(xs.len(), ys.len()));
    let n = std::cmp::min(xs.len(), ys.len());
    for i in (0..n).rev() {
        work.push(Job::Elim(xs[i], ys[i]));
    }
}

fn sort_rank(s: &Sort) -> u8 {
    match s {
        Sort::Univ(..) => 0,
        Sort::Inf(..) => 1,
        Sort::SizeUniv => 2,
        Sort::LockUniv => 3,
        Sort::LevelUniv => 4,
        Sort::IntervalUniv => 5,
        Sort::PiSort(..) => 6,
        Sort::FunSort(..) => 7,
        Sort::UnivSort(..) => 8,
        Sort::MetaS(..) => 9,
        Sort::DefS(..) => 10,
        Sort::DummyS(..) => 11,
    }
}

/// One step of comparing two sorts structurally (upstream's derived `Ord
/// Sort`, with `DummyS` equal to every `DummyS` as `Dummy` is): the
/// constructor, its fields, and the children pushed.  Not by handle: two
/// handles of one sort (a scratch one, or one of another tier) are one sort.
fn compare_sort_step(terms: &Terms, work: &mut JobStack, s: SortId, t: SortId) -> Ordering {
    if s == t {
        return Ordering::Equal;
    }
    match (terms.sort(s), terms.sort(t)) {
        (Sort::Univ(u, l), Sort::Univ(v, k)) => {
            let o = u.cmp(&v);
            if o == Ordering::Equal {
                work.push(Job::Level(l, k));
            }
            o
        }
        (Sort::Inf(u, n), Sort::Inf(v, m)) => (u, n).cmp(&(v, m)),
        (Sort::PiSort(d, a, x), Sort::PiSort(e, b, y)) => {
            let o = abs_rank(x.kind).cmp(&abs_rank(y.kind));
            if o == Ordering::Equal {
                work.push(Job::Sort(x.body, y.body));
                work.push(Job::Sort(a, b));
                work.push(Job::Dom(d, e));
            }
            o
        }
        (Sort::FunSort(a, b), Sort::FunSort(c, d)) => {
            work.push(Job::Sort(b, d));
            work.push(Job::Sort(a, c));
            Ordering::Equal
        }
        (Sort::UnivSort(a), Sort::UnivSort(b)) => {
            work.push(Job::Sort(a, b));
            Ordering::Equal
        }
        (Sort::MetaS(x, _), Sort::MetaS(y, _)) => {
            let o = x.cmp(&y);
            if o == Ordering::Equal {
                push_elims(work, terms.sort_spine(s), terms.sort_spine(t));
            }
            o
        }
        (Sort::DefS(f, _), Sort::DefS(g, _)) => {
            let o = name_order(terms, f, g);
            if o == Ordering::Equal {
                push_elims(work, terms.sort_spine(s), terms.sort_spine(t));
            }
            o
        }
        (Sort::DummyS(_), Sort::DummyS(_)) => Ordering::Equal,
        (x, y) => sort_rank(&x).cmp(&sort_rank(&y)),
    }
}

/// One step of comparing two domains structurally (upstream's derived `Eq
/// Dom`: the `ArgInfo`, `domIsFinite`, `domName`, `domTactic` and the type,
/// whose `Ord` ignores its sort), the children pushed.  Not by handle.
fn compare_dom_step(terms: &Terms, work: &mut JobStack, d: DomId, e: DomId) -> Ordering {
    if d == e {
        return Ordering::Equal;
    }
    let (x, y) = (*terms.dom(d), *terms.dom(e));
    let name = |n| terms.named_name(n).map(|n| (n.thing.thing.as_str(), n.origin));
    let o = arg_info_order(terms, x.info, y.info)
        .then(x.is_finite.cmp(&y.is_finite))
        .then_with(|| name(x.name).cmp(&name(y.name)))
        .then(x.tactic.is_some().cmp(&y.tactic.is_some()));
    if o == Ordering::Equal {
        work.push(Job::Term(x.value, y.value));
        if let (Some(a), Some(b)) = (x.tactic, y.tactic) {
            work.push(Job::Term(a, b));
        }
    }
    o
}

/// Push two spines' elementwise comparison, then the length tiebreak.
fn push_spines(terms: &Terms, work: &mut JobStack, a: TermId, b: TermId) {
    let xs = terms.spine(a);
    let ys = terms.spine(b);
    work.push(Job::Len(xs.len(), ys.len()));
    let n = std::cmp::min(xs.len(), ys.len());
    for i in (0..n).rev() {
        work.push(Job::Elim(xs[i], ys[i]));
    }
}

/// `compare a b` under upstream's `Ord Term` (with the deviations in the
/// module header).  Works on either tier.
#[must_use]
pub fn compare_term(terms: &Terms, a: TermId, b: TermId) -> Ordering {
    let mut work: JobStack = smallvec::smallvec![Job::Term(a, b)];
    while let Some(job) = work.pop() {
        let o = match job {
            Job::Len(m, n) => m.cmp(&n),
            Job::Sort(s, t) => compare_sort_step(terms, &mut work, s, t),
            // Upstream's `Ord Level` is structural: the closed part, then
            // the summands in order, each by offset and atom.
            Job::Level(l, k) => {
                if l == k {
                    continue;
                }
                let (a, b) = (terms.level(l), terms.level(k));
                let o = a.constant.cmp(&b.constant);
                if o == Ordering::Equal {
                    let (xs, ys) = (terms.level_plus(l), terms.level_plus(k));
                    work.push(Job::Len(xs.len(), ys.len()));
                    let n = std::cmp::min(xs.len(), ys.len());
                    for i in (0..n).rev() {
                        work.push(Job::Term(xs[i].atom, ys[i].atom));
                        work.push(Job::Len(xs[i].n as usize, ys[i].n as usize));
                    }
                }
                o
            }
            Job::Dom(d, e) => compare_dom_step(terms, &mut work, d, e),
            Job::Elim(x, y) => match (x, y) {
                // `Apply a `compare` Apply b = a `compare` b`: `Arg`'s derived
                // `Ord`, the `ArgInfo` first.
                (Elim::Apply(i, u), Elim::Apply(j, v)) => {
                    let o = arg_info_order(terms, i, j);
                    if o == Ordering::Equal {
                        work.push(Job::Term(u, v));
                    }
                    o
                }
                // `Proj _ x `compare` Proj _ y = x `compare` y`.
                (Elim::Proj(_, f), Elim::Proj(_, g)) => name_order(terms, f, g),
                (Elim::IApply(x1, y1, r1), Elim::IApply(x2, y2, r2)) => {
                    work.push(Job::Term(r1, r2));
                    work.push(Job::Term(y1, y2));
                    work.push(Job::Term(x1, x2));
                    Ordering::Equal
                }
                (x, y) => elim_rank(&x).cmp(&elim_rank(&y)),
            },
            Job::Term(u, v) => {
                if u == v {
                    continue;
                }
                let (tu, tv) = (terms.term(u), terms.term(v));
                match (tu, tv) {
                    // `Var a b `compare` Var x y = compare (x, b) (a, y)`:
                    // de Bruijn indices sort *down* (#2765).
                    (Term::Var(i, _), Term::Var(j, _)) => {
                        let o = j.cmp(&i);
                        if o == Ordering::Equal {
                            push_spines(terms, &mut work, u, v);
                        }
                        o
                    }
                    (Term::Def(f, _), Term::Def(g, _)) => {
                        let o = name_order(terms, f, g);
                        if o == Ordering::Equal {
                            push_spines(terms, &mut work, u, v);
                        }
                        o
                    }
                    // `Con a _ b `compare` Con x _ y = compare (a, b) (x, y)`;
                    // the `ConInfo` is ignored, and `Ord ConHead` is the name.
                    (Term::Con(c, _, _), Term::Con(d, _, _)) => {
                        let o = name_order(terms, terms.con_head(c).name, terms.con_head(d).name);
                        if o == Ordering::Equal {
                            push_spines(terms, &mut work, u, v);
                        }
                        o
                    }
                    (Term::Lit(l), Term::Lit(k)) => l.cmp(&k),
                    (Term::Lam(i, x), Term::Lam(j, y)) => {
                        let o = arg_info_order(terms, i, j)
                            .then(abs_rank(x.kind).cmp(&abs_rank(y.kind)));
                        if o == Ordering::Equal {
                            work.push(Job::Term(x.body, y.body));
                        }
                        o
                    }
                    // `Ord Type` ignores the sort; the domain, then the
                    // codomain.
                    (Term::Pi(d, x), Term::Pi(e, y)) => {
                        let o = abs_rank(x.kind).cmp(&abs_rank(y.kind));
                        if o == Ordering::Equal {
                            work.push(Job::Term(x.body.term, y.body.term));
                            work.push(Job::Dom(d, e));
                        }
                        o
                    }
                    (Term::Sort(s), Term::Sort(t)) => {
                        work.push(Job::Sort(s, t));
                        Ordering::Equal
                    }
                    (Term::Level(l), Term::Level(k)) => {
                        work.push(Job::Level(l, k));
                        Ordering::Equal
                    }
                    (Term::MetaV(x, _), Term::MetaV(y, _)) => {
                        let o = x.cmp(&y);
                        if o == Ordering::Equal {
                            push_spines(terms, &mut work, u, v);
                        }
                        o
                    }
                    (Term::DontCare(_), Term::DontCare(_)) => Ordering::Equal,
                    (Term::Dummy(..), Term::Dummy(..)) => Ordering::Equal,
                    (x, y) => rank(&x).cmp(&rank(&y)),
                }
            }
        };
        if o != Ordering::Equal {
            return o;
        }
    }
    Ordering::Equal
}

/// [`compare_term`], but answering only where its answer is **upstream's
/// order** and not merely a total order: `Err` names the first step that
/// would have been decided by this port's own interning or allocation order.
///
/// What is upstream's here (`instance Ord Term`, `Substitute.hs:1652-1685`):
///
/// * the constructor rank, `Var` index (descending, #2765), elimination
///   rank, spine length, `Abs`/`NoAbs`;
/// * `MetaV a b `compare` MetaV x y = compare (a, b) (x, y)`, with `Ord
///   MetaId` the derived `(metaId, metaModule)` order (`Syntax/Common.hs:
///   3442`).  Two metas of the module being checked compare by their
///   counters, which both implementations hand out in creation order; this
///   port creates them in upstream's order (it is a port of the same
///   elaborator), so the relative order is upstream's.  `meta_ok` says which
///   metas are of that kind (open and not frozen: an import's metas, whose
///   counters are another module's, are refused);
/// * `Def`/`Con` heads (`Ord QName` = `Ord NameId`, the derived `(counter,
///   module hash)` order, `Syntax/Common.hs:3408`) **within one module**: the
///   scope checker allocates a module's `NameId`s in upstream's order.
///   Across modules the counters are compared first and then the module
///   hash, which this port computes with FNV rather than Murmur64
///   (`top_level_module_name::hash_raw_top_level_module_name`): refused.
///
/// What is refused: names of two modules, literals, `ArgInfo`s, projection
/// names, and anything compared by handle (`Sort`, `Level`, a `Pi` domain)
/// unless the handles are equal.
pub fn compare_term_upstream(
    terms: &Terms,
    meta_ok: &dyn Fn(agda_syntax::common::MetaId) -> bool,
    a: TermId,
    b: TermId,
) -> Result<Ordering, &'static str> {
    const NAME: &str = "two names of different modules (NameId order needs upstream's Murmur64 module hash)";
    const HANDLE: &str = "a literal, ArgInfo, sort, level or Pi domain (compared by this port's interning order)";
    let names = |x: &agda_syntax::abstract_syntax::name::QName,
                 y: &agda_syntax::abstract_syntax::name::QName|
     -> Result<Ordering, &'static str> {
        let (i, j) = (x.name.id, y.name.id);
        if i == j {
            Ok(Ordering::Equal)
        } else if i.1 == j.1 {
            Ok(i.0.cmp(&j.0))
        } else {
            Err(NAME)
        }
    };
    let mut work: JobStack = smallvec::smallvec![Job::Term(a, b)];
    while let Some(job) = work.pop() {
        let o = match job {
            Job::Len(m, n) => m.cmp(&n),
            // Never pushed here: these are compared by handle below.
            Job::Sort(..) | Job::Level(..) | Job::Dom(..) => return Err("a structural sort, level or domain comparison"),
            Job::Elim(x, y) => match (x, y) {
                (Elim::Apply(i, u), Elim::Apply(j, v)) => {
                    if i != j {
                        return Err(HANDLE);
                    }
                    work.push(Job::Term(u, v));
                    Ordering::Equal
                }
                (Elim::Proj(_, f), Elim::Proj(_, g)) => names(terms.qname(f), terms.qname(g))?,
                (Elim::IApply(x1, y1, r1), Elim::IApply(x2, y2, r2)) => {
                    work.push(Job::Term(r1, r2));
                    work.push(Job::Term(y1, y2));
                    work.push(Job::Term(x1, x2));
                    Ordering::Equal
                }
                (x, y) => elim_rank(&x).cmp(&elim_rank(&y)),
            },
            Job::Term(u, v) => {
                if u == v {
                    continue;
                }
                let (tu, tv) = (terms.term(u), terms.term(v));
                match (tu, tv) {
                    (Term::Var(i, _), Term::Var(j, _)) => {
                        let o = j.cmp(&i);
                        if o == Ordering::Equal {
                            push_spines(terms, &mut work, u, v);
                        }
                        o
                    }
                    (Term::Def(f, _), Term::Def(g, _)) => {
                        let o = names(terms.qname(f), terms.qname(g))?;
                        if o == Ordering::Equal {
                            push_spines(terms, &mut work, u, v);
                        }
                        o
                    }
                    (Term::Con(c, _, _), Term::Con(d, _, _)) => {
                        let (f, g) = (terms.con_head(c).name, terms.con_head(d).name);
                        let o = names(terms.qname(f), terms.qname(g))?;
                        if o == Ordering::Equal {
                            push_spines(terms, &mut work, u, v);
                        }
                        o
                    }
                    (Term::Lam(i, x), Term::Lam(j, y)) => {
                        if i != j {
                            return Err(HANDLE);
                        }
                        let o = abs_rank(x.kind).cmp(&abs_rank(y.kind));
                        if o == Ordering::Equal {
                            work.push(Job::Term(x.body, y.body));
                        }
                        o
                    }
                    (Term::MetaV(x, _), Term::MetaV(y, _)) => {
                        if x != y && !(meta_ok(x) && meta_ok(y) && x.module == y.module) {
                            return Err("a metavariable of another module");
                        }
                        let o = x.cmp(&y);
                        if o == Ordering::Equal {
                            push_spines(terms, &mut work, u, v);
                        }
                        o
                    }
                    (Term::DontCare(_), Term::DontCare(_)) => Ordering::Equal,
                    (Term::Dummy(..), Term::Dummy(..)) => Ordering::Equal,
                    (Term::Lit(_), Term::Lit(_))
                    | (Term::Pi(..), Term::Pi(..))
                    | (Term::Sort(_), Term::Sort(_))
                    | (Term::Level(_), Term::Level(_)) => return Err(HANDLE),
                    (x, y) => rank(&x).cmp(&rank(&y)),
                }
            }
        };
        if o != Ordering::Equal {
            return Ok(o);
        }
    }
    Ok(Ordering::Equal)
}

/// `instance Ord PlusLevel`: `compare (Plus n a) (Plus m b) = compare (a,n)
/// (b,m)` — "compare on the atom first.  Makes most sense for levelMax."
#[must_use]
pub fn compare_plus(terms: &Terms, p: super::PlusLevel, q: super::PlusLevel) -> Ordering {
    compare_term(terms, p.atom, q.atom).then(p.n.cmp(&q.n))
}

/// Steps 2 and 3 of `levelMax`'s `removeSubsumed`: `MapS.toAscList .
/// MapS.fromListWith max` keyed by the atom under [`compare_term`].
///
/// Of a run of atoms equal under [`compare_term`] (which differ in their
/// handles only by what `Eq Term` ignores) the one with the **smallest
/// handle** is kept, so the result does not depend on the input order.
/// Nothing that is *not* equal is ever merged and nothing is dropped:
/// every input atom is either in the output or `compare_term`-equal to one
/// that is, with the largest offset among them.
pub fn sort_merge_summands(
    terms: &Terms,
    ps: &mut smallvec::SmallVec<[super::PlusLevel; 4]>,
) {
    if ps.len() <= 1 {
        return;
    }
    ps.sort_by(|p, q| compare_term(terms, p.atom, q.atom).then(p.atom.raw().cmp(&q.atom.raw())));
    let mut w = 0usize;
    for r in 0..ps.len() {
        let p = ps[r];
        if w > 0 && compare_term(terms, ps[w - 1].atom, p.atom) == Ordering::Equal {
            // Sorted by handle within the run, so `ps[w - 1]` keeps the
            // smallest handle; only the offset is merged.
            ps[w - 1].n = std::cmp::max(ps[w - 1].n, p.n);
        } else {
            ps[w] = p;
            w += 1;
        }
    }
    ps.truncate(w);
}
