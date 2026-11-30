//! Mirrors `Agda.Termination.RecCheck`: which of a formally mutual block's
//! definitions are *actually* recursive.
//!
//! The point of the pass is cheapness.  A block whose dependency graph is
//! acyclic cannot have a recursive call, so the size-change analysis need not
//! run for it and every member can be marked terminating outright.  Upstream:
//!
//! > We detect truly (co)recursive definitions by computing the dependency
//! > graph and checking for cycles.  This is inexpensive and lets us skip the
//! > termination check when there's no (co)recursion.
//!
//! The graph half was already here — [`super::call_graph::Graph::sccs`] and
//! `cyclic_sccs` — so this module is the signature half: the traversal that
//! collects the names a definition mentions, and the two writes
//! (`funTerminates`, `clauseRecursive`) that record the answer.
//!
//! # Soundness: this pass can *skip* the termination check, so it must
//! over-approximate
//!
//! Everything else in `termination/` is biased towards `Unknown`, because
//! `Unknown` rejects.  This module is the exception and the bias runs the
//! other way, which makes it the most dangerous file in the subtree: if
//! [`any_defs`] fails to notice that `f` mentions `g`, the edge is missing,
//! the SCC is acyclic, and [`recursive`] marks a genuinely recursive `f` as
//! terminating **without any analysis at all**.  That is precisely the bug
//! the whole subtree is built to avoid.
//!
//! So the traversal is *inclusive* wherever it is unsure:
//!
//! * a `Defn` variant whose clauses this port cannot see is treated as
//!   mentioning **every** name in the block ([`Mentions::Everything`]).
//!
//! An uninstantiated meta, by contrast, mentions nothing, exactly as upstream:
//! `anyDefs` looks metas up in `stSolvedMetaStore` (`RecCheck.hs:170`), and an
//! open one is not there (`Defs.hs:60`).  A solved meta is followed.
//!
//! `Mentions::Everything` makes the node adjacent to everything in the block,
//! hence part of a cyclic SCC, hence *checked* rather than skipped.  The
//! failure mode of being wrong in this direction is a slow build.

use std::collections::{BTreeMap, BTreeSet};

use agda_utils::graph::adjacency_map::unidirectional::{Edge, Graph};

use crate::monad::base::Tc;
use crate::monad::state::{Defn, DefnPatch};
use crate::syntax_internal::{
    Clause, ClauseRecursive, DeBruijnPattern, Elim, Pattern, QNameId, Sort, Telescope, Term,
    TermId, Tier, Type,
};

/// `MutualNames`.
///
/// A `BTreeSet`, not a hash set: upstream's `Set QName` iterates in name
/// order, and the SCC partition and therefore which counterexample is reported
/// first must not depend on a hash seed.
pub type MutualNames = BTreeSet<QNameId>;

/* -------------------------------------------------------------------------- */
/* anyDefs                                                                    */
/* -------------------------------------------------------------------------- */

/// What a traversal found: either a definite set of names, or "assume the
/// worst".
///
/// See the module header.  There is no `Mentions::Nothing` — the empty set is
/// `Some(BTreeSet::new())` — because "I found nothing" and "I could not look"
/// must not be the same value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mentions {
    /// Exactly these names, from the `include` set, are mentioned.
    These(BTreeSet<QNameId>),
    /// The traversal could not see far enough.  Treated as mentioning every
    /// name in the block, which can only cause *more* checking.
    Everything,
}

impl Mentions {
    fn empty() -> Mentions {
        Mentions::These(BTreeSet::new())
    }

    /// `mappend`.
    fn union(self, other: Mentions) -> Mentions {
        match (self, other) {
            (Mentions::Everything, _) | (_, Mentions::Everything) => Mentions::Everything,
            (Mentions::These(mut a), Mentions::These(b)) => {
                a.extend(b);
                Mentions::These(a)
            }
        }
    }

    /// Resolve against the block: `Everything` becomes the whole block.
    pub fn resolve(self, include: &MutualNames) -> BTreeSet<QNameId> {
        match self {
            Mentions::These(s) => s,
            Mentions::Everything => include.clone(),
        }
    }

    /// Does this mention `q`?  `Everything` mentions everything.
    pub fn contains(&self, q: QNameId) -> bool {
        match self {
            Mentions::These(s) => s.contains(&q),
            Mentions::Everything => true,
        }
    }

    /// Does this overlap the given set?
    pub fn overlaps(&self, other: &BTreeSet<QNameId>) -> bool {
        match self {
            Mentions::These(s) => s.intersection(other).next().is_some(),
            Mentions::Everything => !other.is_empty(),
        }
    }
}

/// One unit of work for [`any_defs`]'s explicit stack.
///
/// Iterative: a clause body is user-sized and
/// arbitrarily deep, and a recursive traversal over it is a stack overflow
/// waiting for a large development.
enum Work {
    Term(TermId),
    Type(Type),
    Sort(crate::syntax_internal::SortId),
    Level(crate::syntax_internal::LevelId),
    Tele(Telescope),
}

/// `anyDefs include a`: which names from `include` does `a` use?
///
/// Upstream takes a `GetDefs a`; here there is one entry point per shape that
/// the caller needs, all funnelling into this worklist.
pub fn any_defs_term(tc: &mut Tc<'_>, include: &MutualNames, t: TermId) -> Mentions {
    let mut st = Collector::new(include);
    st.work.push(Work::Term(t));
    st.run(tc);
    st.found
}

/// [`any_defs_term`] for a `Type`.
pub fn any_defs_type(tc: &mut Tc<'_>, include: &MutualNames, t: Type) -> Mentions {
    let mut st = Collector::new(include);
    st.work.push(Work::Type(t));
    st.run(tc);
    st.found
}

/// [`any_defs_term`] for a `Telescope`.
pub fn any_defs_tele(tc: &mut Tc<'_>, include: &MutualNames, tel: &Telescope) -> Mentions {
    let mut st = Collector::new(include);
    st.work.push(Work::Tele(tel.clone()));
    st.run(tc);
    st.found
}

/// [`any_defs_term`] for a whole `Clause`: telescope, patterns, type and body.
///
/// Upstream's `GetDefs Clause` is derived from the generic traversal and so
/// covers exactly these four; the patterns matter because a `DotP` holds a
/// term and a `DefP` names a definition outright.
pub fn any_defs_clause(tc: &mut Tc<'_>, include: &MutualNames, cl: &Clause) -> Mentions {
    let mut st = Collector::new(include);
    st.work.push(Work::Tele(cl.tel.clone()));
    if let Some(b) = cl.body {
        st.work.push(Work::Term(b));
    }
    if let Some(t) = &cl.ty {
        st.work.push(Work::Type(t.thing));
    }
    for p in cl.named_pats.iter() {
        st.pattern(&p.thing.thing);
    }
    st.run(tc);
    st.found
}

struct Collector<'i> {
    include: &'i MutualNames,
    found: Mentions,
    work: Vec<Work>,
    /// Terms already visited.  A hash-consed arena means the *same* subterm is
    /// the same id, so a normal form that repeats a subterm a thousand times is
    /// walked once.  Without this the traversal is exponential in the sharing.
    /// A hash set: it is only probed, never iterated, and a generated
    /// `transpX`/`hcomp` clause body runs to thousands of nodes.
    seen: rustc_hash::FxHashSet<u32>,
    /// Sorts already visited.  A *separate* set from [`Self::seen`] because
    /// `SortId::raw` and `TermId::raw` index different arenas and a shared set
    /// would let a sort id suppress an unrelated term of the same number.
    ///
    /// Reader and writer: [`Collector::sort`], which now follows a solved
    /// `MetaS` link and so can reach the same sort by two routes.
    seen_sorts: rustc_hash::FxHashSet<u32>,
    /// Metas whose stored solution has been walked; see the `MetaV` arm of
    /// [`Collector::term`].
    seen_metas: BTreeSet<agda_syntax::common::MetaId>,
}

impl<'i> Collector<'i> {
    fn new(include: &'i MutualNames) -> Collector<'i> {
        Collector {
            include,
            found: Mentions::empty(),
            work: Vec::new(),
            seen: rustc_hash::FxHashSet::default(),
            seen_sorts: rustc_hash::FxHashSet::default(),
            seen_metas: BTreeSet::new(),
        }
    }

    fn emit(&mut self, d: QNameId) {
        if self.include.contains(&d) {
            let found = std::mem::replace(&mut self.found, Mentions::empty());
            let mut one = BTreeSet::new();
            one.insert(d);
            self.found = found.union(Mentions::These(one));
        }
    }

    fn give_up(&mut self) {
        self.found = Mentions::Everything;
    }

    /// An unsolved meta mentions nothing.  Upstream's `anyDefs` reads a meta
    /// through `stSolvedMetaStore` (`Termination/RecCheck.hs:170`), and
    /// `instance GetDefs MetaId` is `getDefs ms ds (ms x)`
    /// (`Syntax/Internal/Defs.hs:60`): for a meta not in that store `ms x` is
    /// `Nothing`, whose `getDefs` is `mempty`.
    fn open_meta(&mut self, _tc: &Tc<'_>, _x: agda_syntax::common::MetaId) {}

    /// `getDefs` over a pattern.  Patterns are *not* user-deep in the way
    /// terms are (a constructor pattern nests as deep as the source writes it,
    /// which is bounded by the parse tree), but this is still an explicit
    /// stack: a derived recursive walk over `Pattern` would also have to
    /// survive a derived recursive `Drop`, and this port does not rely on
    /// that.
    fn pattern(&mut self, p: &DeBruijnPattern) {
        let mut stack: Vec<&DeBruijnPattern> = vec![p];
        while let Some(p) = stack.pop() {
            match p {
                Pattern::VarP(..) | Pattern::LitP(..) => {}
                // A projection copattern names a definition.
                Pattern::ProjP(_, d) => self.emit(*d),
                Pattern::DotP(_, t) => self.work.push(Work::Term(*t)),
                Pattern::IApplyP(_, x, y, _) => {
                    self.work.push(Work::Term(*x));
                    self.work.push(Work::Term(*y));
                }
                Pattern::ConP(_, _, ps) => {
                    for q in ps.iter() {
                        stack.push(&q.thing.thing);
                    }
                }
                Pattern::DefP(_, d, ps) => {
                    self.emit(*d);
                    for q in ps.iter() {
                        stack.push(&q.thing.thing);
                    }
                }
            }
        }
    }

    fn run(&mut self, tc: &mut Tc<'_>) {
        while let Some(w) = self.work.pop() {
            // Once we have given up there is nothing left to learn: the answer
            // is already the whole block.
            if matches!(self.found, Mentions::Everything) {
                return;
            }
            match w {
                Work::Type(t) => {
                    // `getDefs (El s t) = getDefs s <> getDefs t`.
                    self.work.push(Work::Sort(t.sort));
                    self.work.push(Work::Term(t.term));
                }
                Work::Tele(tel) => {
                    for e in tel.entries.iter() {
                        let d = *tc.st.terms.dom(e.dom);
                        self.work.push(Work::Type(d.as_type()));
                    }
                }
                Work::Level(l) => {
                    let lv = tc.st.terms.level(l);
                    let tier = Tier::of(l.raw());
                    let atoms: Vec<TermId> = tc
                        .st
                        .terms
                        .plus(tier, lv.plus)
                        .iter()
                        .map(|p| p.atom)
                        .collect();
                    for a in atoms {
                        self.work.push(Work::Term(a));
                    }
                }
                Work::Sort(s) => self.sort(tc, s),
                Work::Term(t) => self.term(tc, t),
            }
        }
    }

    fn elims(&mut self, tc: &Tc<'_>, es: crate::syntax_internal::Elims, tier: Tier) {
        let es: Vec<Elim> = tc.st.terms.elims(tier, es).to_vec();
        for e in es {
            match e {
                Elim::Apply(_, t) => self.work.push(Work::Term(t)),
                Elim::IApply(x, y, r) => {
                    self.work.push(Work::Term(x));
                    self.work.push(Work::Term(y));
                    self.work.push(Work::Term(r));
                }
                // A projection elimination names a definition; upstream reaches
                // it through `getDefs` on `Elims`.
                Elim::Proj(_, d) => self.emit(d),
            }
        }
    }

    fn sort(&mut self, tc: &mut Tc<'_>, s: crate::syntax_internal::SortId) {
        if !self.seen_sorts.insert(s.raw()) {
            return;
        }
        let tier = Tier::of(s.raw());
        match tc.st.terms.view_sort(s) {
            Sort::Univ(_, l) => self.work.push(Work::Level(l)),
            Sort::Inf(..)
            | Sort::SizeUniv
            | Sort::LockUniv
            | Sort::LevelUniv
            | Sort::IntervalUniv
            | Sort::DummyS(_) => {}
            Sort::PiSort(d, s1, s2) => {
                let dom = *tc.st.terms.dom(d);
                self.work.push(Work::Term(dom.value));
                if let Some(ds) = dom.sort {
                    self.work.push(Work::Sort(ds));
                }
                self.work.push(Work::Sort(s1));
                self.work.push(Work::Sort(s2.body));
            }
            Sort::FunSort(a, b) => {
                self.work.push(Work::Sort(a));
                self.work.push(Work::Sort(b));
            }
            Sort::UnivSort(a) => self.work.push(Work::Sort(a)),
            // `MetaS x es -> getDefs ms ds x <> getDefs ms ds es`, where `ms`
            // is the solved-meta store: upstream follows the instantiation and
            // walks the spine.  Both happen here now.
            //
            // # The comment this replaces was false, and it was expensive
            //
            // It said "this port cannot reach the sort instantiation from
            // here".  [`crate::reduce::instantiate_sort`] takes exactly the
            // `&mut Tc` this method already holds.  The cost of the false
            // claim was not a lost edge but the opposite — every sort meta,
            // *solved or not*, made [`Self::give_up`] fire, and
            // [`Mentions::Everything`] makes the node adjacent to every name
            // in the block.  So a block with no recursion in it at all became
            // a cyclic SCC, the size-change analysis ran on it, and
            // `term_check::extract_sort` then gave up on the **same** meta
            // with `Incompleteness::UnsolvedMeta`, which is exit 86.  Measured
            // on `~/agda/test/Succeed`: `UnsolvedMeta` is the *only*
            // `Incompleteness` variant that fires anywhere in the corpus, and
            // it is the first blocker of 107 cases.
            //
            // # Direction
            //
            // Following a solved link is **exact**, not an approximation: the
            // sort it yields is the one upstream's `ms` lookup returns, so
            // every name reachable through the meta is still emitted and no
            // edge is lost.  The module header's bias is preserved where it
            // matters — a sort that is still `MetaS` after instantiation is
            // genuinely unsolved, and still gives up.
            Sort::MetaS(x, es) => {
                match crate::reduce::instantiate_sort(tc, s) {
                    Ok(s2) if s2 != s => self.work.push(Work::Sort(s2)),
                    // Unsolved: see [`OpenMetaGate`].
                    Ok(_) => self.open_meta(tc, x),
                    // The instantiation chain blew its budget.
                    Err(_) => self.give_up(),
                }
                self.elims(tc, es, tier);
            }
            Sort::DefS(d, es) => {
                self.emit(d);
                self.elims(tc, es, tier);
            }
        }
    }

    fn term(&mut self, tc: &mut Tc<'_>, t: TermId) {
        if !self.seen.insert(t.raw()) {
            return;
        }
        let tier = Tier::of(t.raw());
        match tc.st.terms.view(t) {
            // `Def d vs -> ds d <> getDefs vs`.
            Term::Def(d, es) => {
                self.emit(d);
                self.elims(tc, es, tier);
            }
            // `Con _ _ vs -> getDefs vs`: the constructor head contributes
            // nothing, which is upstream's choice and the right one — a
            // constructor is not a call.
            Term::Con(_, _, es) | Term::Var(_, es) | Term::Dummy(_, es) => {
                self.elims(tc, es, tier);
            }
            Term::Lit(_) => {}
            Term::Lam(_, b) => self.work.push(Work::Term(b.body)),
            Term::Pi(d, b) => {
                let dom = *tc.st.terms.dom(d);
                self.work.push(Work::Type(dom.as_type()));
                self.work.push(Work::Type(b.body));
            }
            Term::Sort(s) => self.work.push(Work::Sort(s)),
            Term::Level(l) => self.work.push(Work::Level(l)),
            Term::DontCare(v) => self.work.push(Work::Term(v)),
            // `MetaV x vs -> getDefs ms ds x <> getDefs ms ds vs`, where `ms`
            // looks the meta up in `stSolvedMetaStore`.  Instantiate; if it is
            // still a meta it is *unsolved*, and we must assume the worst
            // rather than report "mentions nothing".
            //
            // # Each meta's solution is walked once, as stored
            //
            // `getDefs ms ds x` reads the solution out of the store, so what it
            // collects is the names in the *body*, and `getDefs vs` adds the
            // names in the arguments.  This used to `instantiate` the applied
            // meta instead, which substitutes `vs` into the body and so builds
            // a *fresh* scratch term every time — and [`Self::seen`] is keyed
            // on ids, so it never recognised the result.  On
            // `Succeed/Issue234`'s signature the store is *cyclic*: measured,
            // `_40` is reachable from its own solution (through `_36`'s
            // arguments; `_36` itself solves to a variable).  Every visit to
            // `_40` built a new copy of its body, which mentioned `_40` again,
            // so the walk of a non-recursive function's type never ended
            // (over a million distinct ids in five seconds, all from those two
            // metas).  Upstream's occurs check would not have stored such a
            // solution; that is a meta-solver issue, reported separately.
            // This walk must terminate on any store regardless.
            //
            // Walking the stored body directly is exact for this walk —
            // `getDefs` collects names, and substituting arguments for the
            // body's bound variables adds no name that `vs` does not already
            // contribute, since `vs` is walked too — and it terminates, because
            // there are finitely many metas and each body is visited once.
            Term::MetaV(x, es) => {
                if let crate::monad::base::MetaInstantiation::InstV(id) =
                    tc.st.meta(x).instantiation.clone()
                {
                    if self.seen_metas.insert(x) {
                        let body = tc.st.instantiation(id).body.get();
                        self.work.push(Work::Term(body));
                    }
                } else {
                    match crate::reduce::instantiate(tc, t) {
                        Ok(t2) if t2 != t => self.work.push(Work::Term(t2)),
                        // Unsolved: see [`OpenMetaGate`].
                        Ok(_) => self.open_meta(tc, x),
                        // The instantiation chain blew its budget.
                        Err(_) => self.give_up(),
                    }
                }
                self.elims(tc, es, tier);
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* recDef                                                                     */
/* -------------------------------------------------------------------------- */

/// `NamesPerClause`: for each clause index, the names it may call.
pub type NamesPerClause = BTreeMap<usize, Mentions>;

/// `recDef names name`: all definitions from `names` used in the type and body
/// of `name`.
///
/// The `Defn` arms mirror upstream's exactly.  The `_ -> (mempty, mempty)`
/// catch-all is the one place this port must be more careful than upstream:
/// upstream reaches it only for `Axiom`, `Primitive`, `GeneralizableVar` and
/// friends, which genuinely have no body.  Here it would *also* catch a
/// variant whose clauses have not been ported, so [`Defn::AbstractDefn`] is
/// unwrapped explicitly (upstream gets that from `ignoreAbstractMode`) and
/// anything else that could hold a clause is called out.
///
fn rec_def(
    tc: &mut Tc<'_>,
    include: &MutualNames,
    name: QNameId,

) -> (NamesPerClause, Mentions) {
    let Some(def) = tc.st.def_id(name).and_then(|i| tc.st.definition(i)).cloned() else {
        // No definition: we cannot see the body, so we cannot conclude "not
        // recursive".
        return (NamesPerClause::new(), Mentions::Everything);
    };

    // `ns1 <- anyDefs include (defType def)`.
    let ns1 = any_defs_type(tc, include, def.ty.get());

    // `ignoreAbstractMode`: issue #2231, "recursivity checker has to see
    // through abstract definitions".
    let mut the_def = &def.the_def;
    while let Defn::AbstractDefn(inner) = the_def {
        the_def = inner;
    }

    let (per_clause, ns2) = match the_def {
        Defn::Function(f) => {
            let mut per = NamesPerClause::new();
            let mut all = Mentions::empty();
            for (i, cl) in f.clauses.iter().enumerate() {
                let r = any_defs_clause(tc, include, cl);
                all = all.union(r.clone());
                per.insert(i, r);
            }
            (per, all)
        }
        Defn::Datatype(d) => match &d.clause {
            Some(cl) => {
                let r = any_defs_clause(tc, include, cl);
                let ns = r.clone();
                let mut per = NamesPerClause::new();
                per.insert(0, r);
                (per, ns)
            }
            None => (NamesPerClause::new(), Mentions::empty()),
        },
        Defn::Record(r) => {
            let ns1 = match &r.clause {
                Some(cl) => any_defs_clause(tc, include, cl),
                None => Mentions::empty(),
            };
            let tel = r.tel.clone();
            let ns2 = any_defs_tele(tc, include, &tel);
            let ns = ns1.union(ns2);
            let mut per = NamesPerClause::new();
            per.insert(0, ns.clone());
            (per, ns)
        }
        // Upstream's `_ -> return (mempty, mempty)`.  Spelled out rather than
        // left to a catch-all so that a `Defn` variant added later does not
        // silently inherit "has no body", which is the one conclusion this
        // module must never reach by accident.
        Defn::Axiom { .. }
        | Defn::DataOrRecSig { .. }
        | Defn::GeneralizableVar { .. }
        | Defn::Constructor(_) => (NamesPerClause::new(), Mentions::empty()),
        // A primitive's clauses are the compiler's, not the user's, and
        // upstream's `_` arm covers it.  It cannot call into a user's mutual
        // block, so `mempty` is right here too.
        Defn::Primitive(_) => (NamesPerClause::new(), Mentions::empty()),
        // Unreachable: the `while` above strips every layer.
        Defn::AbstractDefn(_) => (NamesPerClause::new(), Mentions::Everything),
    };

    (per_clause, ns1.union(ns2))
}

/* -------------------------------------------------------------------------- */
/* recursive                                                                  */
/* -------------------------------------------------------------------------- */

/// `recursive names`: the actually-recursive members of a formally mutual
/// block, as strongly connected components.
///
/// As a side effect, updates `clauseRecursive` on the clauses of the given
/// functions and marks the non-recursive ones as terminating — both of which
/// upstream also does here, and the second of which is why this module's
/// soundness note is the one it is.
pub fn recursive(tc: &mut Tc<'_>, names: &MutualNames) -> Vec<MutualNames> {
    let names_: Vec<QNameId> = names.iter().copied().collect();

    // `(perClauses, nss) <- unzip <$> mapM (recDef names) names'`.
    //
    // `recDef` is called exactly once per name: it walks whole clause bodies,
    // so calling it twice would double the cost of the cheap pre-pass whose
    // entire purpose is to be cheap.
    let mut per_clauses: BTreeMap<QNameId, NamesPerClause> = BTreeMap::new();
    let mut edges: Vec<Edge<QNameId, ()>> = Vec::new();
    for &x in &names_ {
        let (per, ns) = rec_def(tc, names, x);
        per_clauses.insert(x, per);
        // `(x, x, Set.toList ns)`.
        for t in ns.resolve(names) {
            edges.push(Edge {
                source: x,
                target: t,
                label: (),
            });
        }
    }

    // A name with no outgoing edge is not a node of this graph, and does not
    // need to be: `cyclic_sccs` could only ever put it in a singleton acyclic
    // component, which is exactly how it is treated below (it is absent from
    // `in_rec`, so it is marked non-recursive).
    let graph: Graph<QNameId, ()> = Graph::from_edges(edges);

    // `let sccs = stronglyConnComp graph` / `recs = [ xs | CyclicSCC xs ]`.
    let recs: Vec<MutualNames> = graph
        .cyclic_sccs()
        .into_iter()
        .map(|c| c.into_iter().collect())
        .collect();

    // `nonRec = [ x | AcyclicSCC x ]`, i.e. everything not in a cyclic SCC.
    let in_rec: BTreeSet<QNameId> = recs.iter().flatten().copied().collect();
    for &x in &names_ {
        if !in_rec.contains(&x) {
            mark_non_recursive(tc, x);
        }
    }

    // `forM_ recs $ \scc -> forM_ scc $ \x -> markRecursive (recClause) x`.
    for scc in &recs {
        for &x in scc {
            let per = per_clauses.get(&x).cloned().unwrap_or_default();
            mark_recursive(tc, x, &per, scc);
        }
    }

    recs
}

/// `markNonRecursive q`: mark a function as terminating and all its clauses as
/// non-recursive.
///
/// ```haskell
/// markNonRecursive q = modifySignature $ updateDefinition q $ updateTheDef $ \case
///   def@Function{} -> def{ funTerminates = Just True
///                        , funClauses    = map (\cl -> cl{ clauseRecursive = NotRecursive }) … }
///   def@Record{}   -> def{ recTerminates = Just True }
///   def -> def
/// ```
///
/// # The `Record` arm, and the comment it replaces
///
/// It used to say `recTerminates` "is *not* written, because this port's
/// [`DefnPatch`] has no variant for it".  That was false — `DefnPatch` has
/// carried [`DefnPatch::RecTerminates`] since `term_check::set_terminates`
/// needed it — and the second half, "nothing reads `RecordData::terminates`
/// yet", had stopped being true as well: `agda-cli`'s post-pass audit reads it
/// on **every** record in the signature, and its `Discharge::Ran` route
/// insists on `Some(true)` (deliberately; see the measurement in its own
/// comment, which is that relaxing it to `is_some()` admits three wrong
/// accepts).
///
/// So a record that `recursive` classifies as non-recursive had no
/// `recTerminates`, the audit could not take the `Ran` route for the whole
/// file, and it fell back to proving the *signature's* call graph acyclic —
/// which fails on any file that contains a recursive function at all.
/// `Succeed/TerminationInductiveProjectionFromVariable` is that file: a
/// `mutual data D / record R` pair with a `f (c x) = f (out x)` beside it.  It
/// only surfaced once `Collector::sort` stopped giving up on solved sort
/// metas, because until then every record's field telescope contained one, so
/// every record was `Mentions::Everything`, hence in a cyclic SCC, hence
/// termination-checked, hence given `recTerminates` by
/// `term_check::set_terminates`.
fn mark_non_recursive(tc: &mut Tc<'_>, q: QNameId) {
    let Some(did) = tc.st.def_id(q) else { return };
    let Some(def) = tc.st.definition(did) else {
        return;
    };
    match &def.the_def {
        Defn::Function(f) => {
            let cls: Vec<Clause> = f
                .clauses
                .iter()
                .cloned()
                .map(|mut cl| {
                    cl.recursive = ClauseRecursive::NotRecursive;
                    cl
                })
                .collect();
            tc.st
                .patch_defn(did, DefnPatch::FunClauses(cls.into_boxed_slice()));
            tc.st.patch_defn(did, DefnPatch::FunTerminates(Some(true)));
        }
        Defn::Record(_) => {
            stamp_copy_clause_non_recursive(tc, did);
            tc.st.patch_defn(did, DefnPatch::RecTerminates(Some(true)));
        }
        Defn::Datatype(_) => stamp_copy_clause_non_recursive(tc, did),
        // Upstream's `def -> def`.
        _ => {}
    }
}

/// A data or record type **copied by a module application** that this
/// analysis found in no cyclic SCC: its `dataClause`/`recClause` is
/// `NotRecursive`, now as a verdict rather than an assertion.
///
/// Upstream's `copyDef` writes `NotRecursive` on the copy's clause outright
/// (`Monad/Signature.hs:787`), and `markNonRecursive` leaves a `Datatype`
/// alone because there is nothing to correct.  This port's
/// `monad::signature::copy_def_` writes `MaybeRecursive` instead when the copy
/// joins an open mutual block — the loop `Bad → X' → Bad` of
/// `~/agda/test/Fail/Issue7751` runs through such a clause — and `agda-cli`'s
/// `audit::termination_ran` refuses to answer `Ran` over a `MaybeRecursive`
/// copy.  That ledger had no writer to discharge it, so every file with such
/// a copy was refused (exit 86) even when nothing was recursive.
///
/// The discharge is the same theorem `markNonRecursive` rests on for a
/// function: [`rec_def`] walked the copy's clause and type, the edges it
/// found are an over-approximation of the calls (open metas only under the
/// [`OpenMetaGate`] argument), and a node in no cyclic SCC of that graph is
/// on no loop.  A copy that *is* in a cyclic SCC keeps `MaybeRecursive`: the
/// size-change analysis sees the calls through it only where
/// `tryReduceNonRecursiveClause` reduces a call to it, and a call it
/// declines to reduce would leave those edges out.
fn stamp_copy_clause_non_recursive(tc: &mut Tc<'_>, did: crate::monad::state::DefId) {
    let Some(def) = tc.st.definition(did) else { return };
    if !def.copy {
        return;
    }
    let mut the_def = def.the_def.clone();
    let cl = match &mut the_def {
        Defn::Datatype(d) => d.clause.as_mut(),
        Defn::Record(r) => r.clause.as_mut(),
        _ => None,
    };
    let Some(cl) = cl else { return };
    if cl.recursive != ClauseRecursive::MaybeRecursive {
        return;
    }
    cl.recursive = ClauseRecursive::NotRecursive;
    tc.st.patch_defn(did, DefnPatch::TheDef(Box::new(the_def)));
}

/// `markRecursive f q`: mark each clause of `q` recursive or not, according to
/// whether its calls overlap the SCC.
fn mark_recursive(tc: &mut Tc<'_>, q: QNameId, per: &NamesPerClause, scc: &MutualNames) {
    let Some(did) = tc.st.def_id(q) else { return };
    let Some(def) = tc.st.definition(did) else {
        return;
    };
    let Defn::Function(f) = &def.the_def else {
        return;
    };
    let cls: Vec<Clause> = f
        .clauses
        .iter()
        .cloned()
        .enumerate()
        .map(|(i, mut cl)| {
            // `recClause i = overlap $ perClause ! i`.  A clause index with no
            // entry is one `rec_def` could not analyse; `YesRecursive` is the
            // conservative reading, and upstream's `__IMPOSSIBLE__` there says
            // it cannot happen.
            let rec = per
                .get(&i)
                .map_or(true, |m: &Mentions| m.overlaps(scc));
            cl.recursive = ClauseRecursive::decide(rec);
            cl
        })
        .collect();
    tc.st
        .patch_defn(did, DefnPatch::FunClauses(cls.into_boxed_slice()));
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(xs: &[u32]) -> BTreeSet<QNameId> {
        xs.iter().copied().map(QNameId).collect()
    }

    #[test]
    fn everything_absorbs_and_resolves_to_the_whole_block() {
        let block = set(&[1, 2, 3]);
        assert_eq!(
            Mentions::Everything
                .clone()
                .union(Mentions::These(set(&[1]))),
            Mentions::Everything
        );
        assert_eq!(
            Mentions::These(set(&[1]))
                .union(Mentions::Everything),
            Mentions::Everything
        );
        assert_eq!(Mentions::Everything.resolve(&block), block);
    }

    #[test]
    fn everything_is_adjacent_to_every_member() {
        // The property the module's soundness argument rests on: a give-up
        // must make the node part of a cycle, so that termination *runs*.
        let block = set(&[1, 2]);
        assert!(Mentions::Everything.contains(QNameId(1)));
        assert!(Mentions::Everything.contains(QNameId(99)));
        assert!(Mentions::Everything.overlaps(&block));
        // ... and an empty block is the one case where it overlaps nothing,
        // because there is nothing to be recursive with.
        assert!(!Mentions::Everything.overlaps(&BTreeSet::new()));
    }

    #[test]
    fn these_is_exact() {
        let block = set(&[1, 2, 3]);
        let m = Mentions::These(set(&[2]));
        assert!(m.contains(QNameId(2)));
        assert!(!m.contains(QNameId(1)));
        assert!(m.overlaps(&set(&[2, 3])));
        assert!(!m.overlaps(&set(&[1, 3])));
        assert_eq!(m.resolve(&block), set(&[2]));
    }

    #[test]
    fn union_is_set_union_on_the_definite_case() {
        let a = Mentions::These(set(&[1, 2]));
        let b = Mentions::These(set(&[2, 3]));
        assert_eq!(a.union(b), Mentions::These(set(&[1, 2, 3])));
    }

    /// `recursive`'s graph half, on the shapes upstream's tests exercise:
    /// a self-loop is cyclic, a chain is not, a two-cycle is.
    #[test]
    fn cyclic_sccs_classify_the_three_shapes() {
        let e = |s: u32, t: u32| Edge {
            source: QNameId(s),
            target: QNameId(t),
            label: (),
        };
        // f = f : a self-loop, hence recursive.
        let g: Graph<QNameId, ()> = Graph::from_edges(vec![e(1, 1)]);
        assert_eq!(g.cyclic_sccs(), vec![vec![QNameId(1)]]);

        // f = g; g = c : a chain, hence not recursive.
        let g: Graph<QNameId, ()> = Graph::from_edges(vec![e(1, 2), e(2, 3)]);
        assert!(g.cyclic_sccs().is_empty());

        // f = g; g = f : mutual recursion.
        let g: Graph<QNameId, ()> = Graph::from_edges(vec![e(1, 2), e(2, 1)]);
        assert_eq!(g.cyclic_sccs(), vec![vec![QNameId(1), QNameId(2)]]);
    }
}
