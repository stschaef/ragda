//! `Agda.TypeChecking.Coverage.SplitPattern`: the patterns the coverage
//! checker splits, and substitution of them.
//!
//! A [`SplitPattern`] is a [`DeBruijnPattern`]
//! whose variables additionally remember the literals a *previous* match has
//! already ruled out (Agda issue #708).
//!
//! # Why the excluded literals are a soundness question, not a nicety
//!
//! Splitting on a literal produces one branch per literal the clauses mention
//! plus a [`SplitTag::SplitCatchall`](super::split_tree::SplitTag::SplitCatchall)
//! branch for "none of those".  The catchall branch's pattern variable *is* a
//! variable, so if it carried no memory of which literals got it here, matching
//! it against the same literal clause would block on that literal again and the
//! checker would either loop or, worse, decide the branch was covered by the
//! clause that sent it there.  `splitExcludedLits` is what makes
//! `super::r#match`'s `match_pat` answer `No` in that position, and dropping it
//! would be a wrong accept with no symptom.  It is therefore carried through
//! substitution ([`SplitPatSubst`] below) and never discarded.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream reuses `Substitution' a` at `a = SplitPattern`.  Here
//!   `Substitution` is an arena node over `TermId` and cannot be reused at a
//!   non-arena payload, so [`SplitPatSubst`] is a separate boxed enum with the
//!   same six constructors — exactly the trade
//!   [`PatSubst`](crate::rules::lhs::unify::PatSubst) already makes.
//! * `usePatternInfo` is not applied.  `Terms` has no writer for the
//!   `PatternInfo` table (see `rules/lhs.rs`'s "Interface requests"), so every
//!   pattern this port builds carries `PatternInfoId(0)` and nothing reads it.
//!   The consequence is confined to *printing*: `PatOSplit` versus `PatOVar`
//!   changes how a missing case is rendered, not whether it is missing.
//! * The pattern traversals below use an explicit worklist rather than the
//!   Rust stack.  A split pattern's depth grows by one per nested split, which
//!   is user-controlled.

use agda_syntax::common::{Arg, Named, NamedArg};
use agda_utils::Symbol;

use crate::monad::base::{Tc, TCM};
use crate::monad::state::Defn;
use crate::substitute::{
    apply_subst_dom, apply_subst_term, apply_subst_type, cons_s, empty_s, id_s, lift_s,
    strengthen_s, wk_s,
};
use crate::syntax_internal::{
    DBPatVar, DeBruijnPattern, DomId, LitId, Pattern, PatternInfoId, SubstId, Telescope, Term,
    TermId, Tier, Type,
};

/// `SplitPatVar`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SplitPatVar {
    /// `splitPatVarName`.
    pub name: Symbol,
    /// `splitPatVarIndex`.
    pub index: u32,
    /// `splitExcludedLits`: literals a previous match ruled out here.
    pub excluded_lits: Vec<LitId>,
}

impl SplitPatVar {
    /// `toSplitVar`.
    #[must_use]
    pub fn of_db(x: &DBPatVar) -> SplitPatVar {
        SplitPatVar {
            name: x.name,
            index: x.index,
            excluded_lits: Vec::new(),
        }
    }
    /// `fromSplitVar`.
    #[must_use]
    pub fn to_db(&self) -> DBPatVar {
        DBPatVar {
            name: self.name,
            index: self.index,
        }
    }
    /// `deBruijnNamedVar`.
    #[must_use]
    pub fn new(name: Symbol, index: u32) -> SplitPatVar {
        SplitPatVar {
            name,
            index,
            excluded_lits: Vec::new(),
        }
    }
}

/// `SplitPattern = Pattern' SplitPatVar`.
pub type SplitPattern = Pattern<SplitPatVar>;

/// `underscore`.
#[must_use]
pub fn underscore() -> Symbol {
    agda_utils::intern("_")
}

/* -------------------------------------------------------------------------- */
/* Mapping the variable payload, iteratively                                  */
/* -------------------------------------------------------------------------- */

/// Rebuild a pattern with a different variable payload.
///
/// The one traversal `to_split_pattern` and `from_split_pattern` are both
/// instances of, written once with a task stack so that neither can recurse on
/// a user-sized pattern.
fn map_pat_var<A, B>(p: &Pattern<A>, f: &mut impl FnMut(&A) -> B) -> Pattern<B>
where
    A: Clone,
{
    enum Task<'a, A> {
        Visit(&'a Pattern<A>),
        /// Pop `n` finished subpatterns and rebuild the node.
        Assemble(Shell, usize),
    }
    /// The node minus its children.
    enum Shell {
        Con(
            crate::syntax_internal::ConHeadId,
            Box<crate::syntax_internal::ConPatternInfo>,
            Vec<Arg<Option<agda_syntax::common::NamedName>>>,
        ),
        Def(
            PatternInfoId,
            crate::syntax_internal::QNameId,
            Vec<Arg<Option<agda_syntax::common::NamedName>>>,
        ),
    }
    fn shells<A>(ps: &[NamedArg<Pattern<A>>]) -> Vec<Arg<Option<agda_syntax::common::NamedName>>> {
        ps.iter()
            .map(|q| Arg::new(q.info.clone(), q.thing.name.clone()))
            .collect()
    }
    fn rewrap<B>(
        wrappers: Vec<Arg<Option<agda_syntax::common::NamedName>>>,
        kids: Vec<Pattern<B>>,
    ) -> Box<[NamedArg<Pattern<B>>]> {
        wrappers
            .into_iter()
            .zip(kids)
            .map(|(w, k)| Arg::new(w.info, Named { name: w.thing, thing: k }))
            .collect()
    }

    let mut tasks: Vec<Task<'_, A>> = vec![Task::Visit(p)];
    let mut out: Vec<Pattern<B>> = Vec::new();
    while let Some(t) = tasks.pop() {
        match t {
            Task::Visit(Pattern::VarP(i, x)) => out.push(Pattern::VarP(*i, f(x))),
            Task::Visit(Pattern::DotP(i, u)) => out.push(Pattern::DotP(*i, *u)),
            Task::Visit(Pattern::LitP(i, l)) => out.push(Pattern::LitP(*i, *l)),
            Task::Visit(Pattern::ProjP(o, d)) => out.push(Pattern::ProjP(*o, *d)),
            Task::Visit(Pattern::IApplyP(i, u, v, x)) => {
                out.push(Pattern::IApplyP(*i, *u, *v, f(x)));
            }
            Task::Visit(Pattern::ConP(c, ci, ps)) => {
                tasks.push(Task::Assemble(
                    Shell::Con(*c, ci.clone(), shells(ps)),
                    ps.len(),
                ));
                for q in ps.iter().rev() {
                    tasks.push(Task::Visit(&q.thing.thing));
                }
            }
            Task::Visit(Pattern::DefP(i, d, ps)) => {
                tasks.push(Task::Assemble(Shell::Def(*i, *d, shells(ps)), ps.len()));
                for q in ps.iter().rev() {
                    tasks.push(Task::Visit(&q.thing.thing));
                }
            }
            Task::Assemble(shell, n) => {
                let kids = out.split_off(out.len() - n);
                out.push(match shell {
                    Shell::Con(c, ci, ws) => Pattern::ConP(c, ci, rewrap(ws, kids)),
                    Shell::Def(i, d, ws) => Pattern::DefP(i, d, rewrap(ws, kids)),
                });
            }
        }
    }
    out.pop().expect("one root")
}

/// `toSplitPatterns`, at one pattern.
#[must_use]
pub fn to_split_pattern(p: &DeBruijnPattern) -> SplitPattern {
    map_pat_var(p, &mut SplitPatVar::of_db)
}

/// `fromSplitPattern`.
#[must_use]
pub fn from_split_pattern(p: &SplitPattern) -> DeBruijnPattern {
    map_pat_var(p, &mut SplitPatVar::to_db)
}

/// `toSplitPatterns`.
#[must_use]
pub fn to_split_patterns(ps: &[NamedArg<DeBruijnPattern>]) -> Vec<NamedArg<SplitPattern>> {
    ps.iter()
        .map(|p| {
            Arg::new(
                p.info.clone(),
                Named {
                    name: p.thing.name.clone(),
                    thing: to_split_pattern(&p.thing.thing),
                },
            )
        })
        .collect()
}

/// `fromSplitPatterns`.
#[must_use]
pub fn from_split_patterns(ps: &[NamedArg<SplitPattern>]) -> Vec<NamedArg<DeBruijnPattern>> {
    ps.iter()
        .map(|p| {
            Arg::new(
                p.info.clone(),
                Named {
                    name: p.thing.name.clone(),
                    thing: from_split_pattern(&p.thing.thing),
                },
            )
        })
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Substitution                                                               */
/* -------------------------------------------------------------------------- */

/// `SplitPSubstitution = Substitution' SplitPattern`.
///
/// # Deviation from the Haskell original
///
/// The spine is a `Vec`, innermost node first, not a cons list.  Two reasons,
/// and the second is the important one:
///
/// * consing is a `push` rather than an allocation per node;
/// * a `Box`-linked list of this shape has a **recursive derived `Drop`**, and
///   the spine grows by one node per case split, which is user-sized.  A `Vec`
///   has no recursive `Drop` at all, which is better than hand-writing one.
#[derive(Clone, Debug, Default)]
pub struct SplitPatSubst {
    /// Innermost (closest to `base`) first, so that consing is a `push`.
    /// [`Self::lookup`] walks it in reverse.
    nodes: Vec<SplitPatSubstNode>,
    /// What the spine bottoms out in.
    base: SplitPatSubstBase,
}

#[derive(Clone, Debug)]
enum SplitPatSubstNode {
    /// `p :# rho`.
    Cons(SplitPattern),
    /// `Strengthen n rho`.
    Strengthen(u32),
    /// `Wk n rho`.
    Wk(u32),
    /// `Lift n rho`.
    Lift(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
enum SplitPatSubstBase {
    #[default]
    Id,
    Empty,
}

impl SplitPatSubst {
    /// `idS`.
    #[must_use]
    pub fn id() -> SplitPatSubst {
        SplitPatSubst::default()
    }
    /// `emptyS`.
    #[must_use]
    pub fn empty() -> SplitPatSubst {
        SplitPatSubst {
            nodes: Vec::new(),
            base: SplitPatSubstBase::Empty,
        }
    }
    /// `raiseS n`.
    #[must_use]
    pub fn raise(n: u32) -> SplitPatSubst {
        SplitPatSubst::id().then_wk(n)
    }
    /// `consS p rho`, with `self` the `rho`.
    #[must_use]
    pub fn then_cons(mut self, p: SplitPattern) -> SplitPatSubst {
        self.nodes.push(SplitPatSubstNode::Cons(p));
        self
    }
    /// `wkS n rho`.
    #[must_use]
    pub fn then_wk(mut self, n: u32) -> SplitPatSubst {
        if n != 0 {
            self.nodes.push(SplitPatSubstNode::Wk(n));
        }
        self
    }
    /// `liftS n rho`.
    #[must_use]
    pub fn then_lift(mut self, n: u32) -> SplitPatSubst {
        if n != 0 && !self.is_id() {
            self.nodes.push(SplitPatSubstNode::Lift(n));
        }
        self
    }
    /// `strengthenS n rho`.
    #[must_use]
    pub fn then_strengthen(mut self, n: u32) -> SplitPatSubst {
        if n != 0 {
            self.nodes.push(SplitPatSubstNode::Strengthen(n));
        }
        self
    }
    /// Is this the identity?
    #[must_use]
    pub fn is_id(&self) -> bool {
        self.nodes.is_empty() && self.base == SplitPatSubstBase::Id
    }

    /// `toSplitPSubst`.
    #[must_use]
    pub fn of_pat_subst(rho: &crate::rules::lhs::unify::PatSubst) -> SplitPatSubst {
        use crate::rules::lhs::unify::PatSubst as P;
        // Iterative over the spine: it is the same user-sized list.
        let mut spine: Vec<&P> = Vec::new();
        let mut cur = rho;
        let base = loop {
            match cur {
                P::Id => break SplitPatSubstBase::Id,
                P::Empty => break SplitPatSubstBase::Empty,
                P::Cons(_, t) | P::Strengthen(_, t) | P::Wk(_, t) | P::Lift(_, t) => {
                    spine.push(cur);
                    cur = t;
                }
            }
        };
        let mut nodes = Vec::with_capacity(spine.len());
        // `spine` is outermost-first; `nodes` is innermost-first.
        for node in spine.into_iter().rev() {
            nodes.push(match node {
                P::Cons(p, _) => SplitPatSubstNode::Cons(to_split_pattern(p)),
                P::Strengthen(n, _) => SplitPatSubstNode::Strengthen(*n),
                P::Wk(n, _) => SplitPatSubstNode::Wk(*n),
                P::Lift(n, _) => SplitPatSubstNode::Lift(*n),
                P::Id | P::Empty => unreachable!("not pushed"),
            });
        }
        SplitPatSubst { nodes, base }
    }

    /// `lookupS`.  The `terms` arena is for raising the terms inside the
    /// pattern found (a dot pattern's, a path pattern's endpoints, a
    /// constructor pattern's type), as `raise` at `SplitPattern` does.
    pub fn lookup(&self, terms: &mut crate::syntax_internal::Terms, i: u32) -> TCM<SplitPattern> {
        let mut raise: u32 = 0;
        let mut i = i;
        for node in self.nodes.iter().rev() {
            match node {
                SplitPatSubstNode::Cons(p) => {
                    if i == 0 {
                        return Ok(raise_split_pattern(terms, raise, p));
                    }
                    i -= 1;
                }
                SplitPatSubstNode::Strengthen(n) => {
                    if i < *n {
                        // `__IMPOSSIBLE__` upstream: strengthening away a
                        // variable that is still used.
                        return crate::monad::base::impossible();
                    }
                    i -= *n;
                }
                SplitPatSubstNode::Wk(n) => raise += *n,
                SplitPatSubstNode::Lift(n) => {
                    if i < *n {
                        return Ok(var_pat(i + raise));
                    }
                    i -= *n;
                    raise += *n;
                }
            }
        }
        match self.base {
            SplitPatSubstBase::Id => Ok(var_pat(i + raise)),
            SplitPatSubstBase::Empty => crate::monad::base::impossible(),
        }
    }

    /// `fmap patternToTerm`: the ordinary arena substitution this one induces.
    /// Everything that is not a pattern goes through this.
    pub fn to_terms(&self, tc: &mut Tc<'_>) -> TCM<SubstId> {
        let mut out = match self.base {
            SplitPatSubstBase::Id => id_s(),
            SplitPatSubstBase::Empty => empty_s(&mut tc.st.terms),
        };
        for node in &self.nodes {
            out = match node {
                SplitPatSubstNode::Cons(p) => {
                    let d = from_split_pattern(p);
                    let u = crate::rules::lhs::unify::pattern_to_term(tc, &d)?;
                    cons_s(&mut tc.st.terms, u, out)
                }
                SplitPatSubstNode::Strengthen(n) => strengthen_s(&mut tc.st.terms, *n, out),
                SplitPatSubstNode::Wk(n) => wk_s(&mut tc.st.terms, *n, out),
                SplitPatSubstNode::Lift(n) => lift_s(&mut tc.st.terms, *n, out),
            };
        }
        Ok(out)
    }

    /// `applySplitPSubst` at a telescope.
    pub fn apply_tele(&self, tc: &mut Tc<'_>, tel: &Telescope) -> TCM<Telescope> {
        if self.is_id() {
            return Ok(tel.clone());
        }
        let rho = self.to_terms(tc)?;
        Ok(crate::substitute::apply_subst_tele(
            &mut tc.st.terms,
            Tier::Scratch,
            rho,
            tel,
        ))
    }

    /// `applySplitPSubst` at a type.
    pub fn apply_type(&self, tc: &mut Tc<'_>, t: Type) -> TCM<Type> {
        if self.is_id() {
            return Ok(t);
        }
        let rho = self.to_terms(tc)?;
        Ok(apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, t))
    }

    /// `applySplitPSubst` at a term.
    pub fn apply_term(&self, tc: &mut Tc<'_>, u: TermId) -> TCM<TermId> {
        if self.is_id() {
            return Ok(u);
        }
        let rho = self.to_terms(tc)?;
        Ok(apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, u))
    }

    /// `applySplitPSubst` at a domain.
    pub fn apply_dom(&self, tc: &mut Tc<'_>, d: DomId) -> TCM<DomId> {
        if self.is_id() {
            return Ok(d);
        }
        let rho = self.to_terms(tc)?;
        Ok(apply_subst_dom(&mut tc.st.terms, Tier::Scratch, rho, d))
    }

    /// `applySubst` at a list of split patterns.
    pub fn apply_patterns(
        &self,
        tc: &mut Tc<'_>,
        ps: &[NamedArg<SplitPattern>],
    ) -> TCM<Vec<NamedArg<SplitPattern>>> {
        if self.is_id() {
            return Ok(ps.to_vec());
        }
        let terms_rho = self.to_terms(tc)?;
        let mut out = Vec::with_capacity(ps.len());
        for p in ps {
            out.push(Arg::new(
                p.info.clone(),
                Named {
                    name: p.thing.name.clone(),
                    thing: self.apply_pattern_with(tc, terms_rho, &p.thing.thing)?,
                },
            ));
        }
        Ok(out)
    }

    /// `applySubst` at one split pattern.
    pub fn apply_pattern(&self, tc: &mut Tc<'_>, p: &SplitPattern) -> TCM<SplitPattern> {
        if self.is_id() {
            return Ok(p.clone());
        }
        let terms_rho = self.to_terms(tc)?;
        self.apply_pattern_with(tc, terms_rho, p)
    }

    /// The worker.  Iterative, with the same task/output stacks as
    /// [`map_pat_var`]: the depth here is the number of nested splits.
    fn apply_pattern_with(
        &self,
        tc: &mut Tc<'_>,
        terms_rho: SubstId,
        p: &SplitPattern,
    ) -> TCM<SplitPattern> {
        enum Task<'a> {
            Visit(&'a SplitPattern),
            Assemble(Shell, usize),
        }
        enum Shell {
            Con(
                crate::syntax_internal::ConHeadId,
                Box<crate::syntax_internal::ConPatternInfo>,
                Vec<Arg<Option<agda_syntax::common::NamedName>>>,
            ),
            Def(
                PatternInfoId,
                crate::syntax_internal::QNameId,
                Vec<Arg<Option<agda_syntax::common::NamedName>>>,
            ),
        }
        fn shells(
            ps: &[NamedArg<SplitPattern>],
        ) -> Vec<Arg<Option<agda_syntax::common::NamedName>>> {
            ps.iter()
                .map(|q| Arg::new(q.info.clone(), q.thing.name.clone()))
                .collect()
        }

        let mut tasks: Vec<Task<'_>> = vec![Task::Visit(p)];
        let mut out: Vec<SplitPattern> = Vec::new();
        while let Some(t) = tasks.pop() {
            match t {
                Task::Visit(Pattern::VarP(vi, x)) => {
                    let q = self.lookup(&mut tc.st.terms, x.index)?;
                    let q = use_name(x.name, use_excluded_lits(&x.excluded_lits, q));
                    out.push(use_pattern_info(&tc.st.terms, *vi, q));
                }
                Task::Visit(Pattern::DotP(i, u)) => {
                    let u = apply_subst_term(&mut tc.st.terms, Tier::Scratch, terms_rho, *u);
                    out.push(Pattern::DotP(*i, u));
                }
                Task::Visit(Pattern::LitP(i, l)) => out.push(Pattern::LitP(*i, *l)),
                Task::Visit(Pattern::ProjP(o, d)) => out.push(Pattern::ProjP(*o, *d)),
                Task::Visit(Pattern::IApplyP(i, u, v, x)) => {
                    let u = apply_subst_term(&mut tc.st.terms, Tier::Scratch, terms_rho, *u);
                    let v = apply_subst_term(&mut tc.st.terms, Tier::Scratch, terms_rho, *v);
                    let q = self.lookup(&mut tc.st.terms, x.index)?;
                    let q = use_name(x.name, use_excluded_lits(&x.excluded_lits, q));
                    // `useEndPoints`: only a variable-shaped pattern can carry
                    // endpoints, and upstream `__IMPOSSIBLE__`s otherwise.
                    match q {
                        Pattern::VarP(_, y) | Pattern::IApplyP(_, _, _, y) => {
                            out.push(Pattern::IApplyP(*i, u, v, y));
                        }
                        _ => {
                            return Err(crate::monad::base::TCErr::NotImplemented(
                                "substituting a non-variable into a path pattern",
                            ))
                        }
                    }
                }
                Task::Visit(Pattern::ConP(c, ci, ps)) => {
                    let mut ci = ci.clone();
                    if let Some(t) = ci.ty.take() {
                        let ty =
                            apply_subst_type(&mut tc.st.terms, Tier::Scratch, terms_rho, t.thing);
                        ci.ty = Some(Arg::new(t.info, ty));
                    }
                    tasks.push(Task::Assemble(Shell::Con(*c, ci, shells(ps)), ps.len()));
                    for q in ps.iter().rev() {
                        tasks.push(Task::Visit(&q.thing.thing));
                    }
                }
                Task::Visit(Pattern::DefP(i, d, ps)) => {
                    tasks.push(Task::Assemble(Shell::Def(*i, *d, shells(ps)), ps.len()));
                    for q in ps.iter().rev() {
                        tasks.push(Task::Visit(&q.thing.thing));
                    }
                }
                Task::Assemble(shell, n) => {
                    let kids = out.split_off(out.len() - n);
                    let rewrap = |ws: Vec<Arg<Option<agda_syntax::common::NamedName>>>| {
                        ws.into_iter()
                            .zip(kids)
                            .map(|(w, k)| Arg::new(w.info, Named { name: w.thing, thing: k }))
                            .collect::<Box<[_]>>()
                    };
                    out.push(match shell {
                        Shell::Con(c, ci, ws) => Pattern::ConP(c, ci, rewrap(ws)),
                        Shell::Def(i, d, ws) => Pattern::DefP(i, d, rewrap(ws)),
                    });
                }
            }
        }
        Ok(out.pop().expect("one root"))
    }
}

/// `useName`.
/// `usePatternInfo i p` (`Substitute.hs:1344`): the substituted pattern takes
/// over the variable's pattern info, unless it was made by a split or is
/// absurd.  Only the printer reads pattern infos.
fn use_pattern_info(terms: &crate::syntax_internal::Terms, i: PatternInfoId, p: SplitPattern) -> SplitPattern {
    use crate::syntax_internal::PatOrigin;
    let origin_of = |j: PatternInfoId| terms.pattern_info(j).origin.clone();
    let keep = |j: PatternInfoId| matches!(origin_of(j), PatOrigin::PatOSplit | PatOrigin::PatOAbsurd);
    match p {
        Pattern::VarP(j, x) if !keep(j) => Pattern::VarP(i, x),
        Pattern::DotP(j, u) if !keep(j) => Pattern::DotP(i, u),
        Pattern::ConP(c, mut ci, ps) if !keep(ci.info) => {
            ci.info = i;
            Pattern::ConP(c, ci, ps)
        }
        Pattern::DefP(j, q, ps) if !keep(j) => Pattern::DefP(i, q, ps),
        Pattern::LitP(j, l) if !keep(j) => Pattern::LitP(i, l),
        Pattern::IApplyP(j, t, u, x) if !keep(j) => Pattern::IApplyP(i, t, u, x),
        p => p,
    }
}

fn use_name(n: Symbol, p: SplitPattern) -> SplitPattern {
    match p {
        Pattern::VarP(i, mut x) if x.name == underscore() => {
            x.name = n;
            Pattern::VarP(i, x)
        }
        p => p,
    }
}

/// `useExcludedLits`.  **Never drops the incoming list**; see the module
/// documentation for why that matters.
fn use_excluded_lits(lits: &[LitId], p: SplitPattern) -> SplitPattern {
    match p {
        Pattern::VarP(i, mut x) => {
            let mut all = lits.to_vec();
            all.extend(x.excluded_lits.iter().copied());
            x.excluded_lits = all;
            Pattern::VarP(i, x)
        }
        p => p,
    }
}

/// `deBruijnVar` at [`SplitPattern`].
#[must_use]
pub fn var_pat(i: u32) -> SplitPattern {
    Pattern::VarP(PatternInfoId(0), SplitPatVar::new(underscore(), i))
}

/// `raise n` at a [`SplitPattern`]: `applySubst (raiseS n)` through the
/// pattern's `Subst` instance (`Substitute.hs`), which moves the pattern
/// variables *and* the terms a pattern carries: a dot pattern's term, a path
/// pattern's endpoints and a constructor pattern's `conPType`.
///
/// This used to move the variables only.  A dot pattern made by one split and
/// then lifted over the telescope after the split variable (`liftS |Δ₂| ρ`)
/// kept pointing into the shorter context: `test/interaction/Issue3080`
/// printed `lift .(suc i) (fsuc' n refl i)` for agda's `.(suc n)`.
#[must_use]
pub fn raise_split_pattern(
    terms: &mut crate::syntax_internal::Terms,
    n: u32,
    p: &SplitPattern,
) -> SplitPattern {
    if n == 0 {
        return p.clone();
    }
    let mut q = map_pat_var(p, &mut |x: &SplitPatVar| SplitPatVar {
        name: x.name,
        index: x.index + n,
        excluded_lits: x.excluded_lits.clone(),
    });
    let rho = crate::substitute::raise_s(terms, n);
    // Iterative: the depth is the number of nested splits.
    let mut stack: Vec<&mut SplitPattern> = vec![&mut q];
    while let Some(p) = stack.pop() {
        match p {
            Pattern::DotP(_, u) => *u = apply_subst_term(terms, Tier::Scratch, rho, *u),
            Pattern::IApplyP(_, u, v, _) => {
                *u = apply_subst_term(terms, Tier::Scratch, rho, *u);
                *v = apply_subst_term(terms, Tier::Scratch, rho, *v);
            }
            Pattern::ConP(_, ci, ps) => {
                if let Some(t) = ci.ty.as_mut() {
                    t.thing = apply_subst_type(terms, Tier::Scratch, rho, t.thing);
                }
                stack.extend(ps.iter_mut().map(|a| &mut a.thing.thing));
            }
            Pattern::DefP(_, _, ps) => stack.extend(ps.iter_mut().map(|a| &mut a.thing.thing)),
            Pattern::VarP(..) | Pattern::LitP(..) | Pattern::ProjP(..) => {}
        }
    }
    q
}

/* -------------------------------------------------------------------------- */
/* isTrivialPattern                                                           */
/* -------------------------------------------------------------------------- */

/// `isTrivialPattern`: does this pattern match anything (modulo eta)?
///
/// Used only to decide whether a clause is *exact*, which drives the
/// `--exact-split` warning.  Answering `false` too often costs a spurious
/// warning; answering `true` too often suppresses one.  Neither changes what is
/// accepted, so the eta case is approximated conservatively (`false` unless the
/// constructor is demonstrably a record constructor with eta).
pub fn is_trivial_pattern<X>(tc: &mut Tc<'_>, p: &Pattern<X>) -> TCM<bool> {
    let mut work: Vec<&Pattern<X>> = vec![p];
    while let Some(p) = work.pop() {
        match p {
            Pattern::VarP(..) | Pattern::DotP(..) | Pattern::IApplyP(..) => {}
            Pattern::DefP(..) | Pattern::LitP(..) | Pattern::ProjP(..) => return Ok(false),
            Pattern::ConP(c, ci, ps) => {
                if !ci.lazy && !is_eta_con(tc, *c) {
                    return Ok(false);
                }
                work.extend(ps.iter().map(|q| &q.thing.thing));
            }
        }
    }
    Ok(true)
}

/// `isEtaCon`: is `c` the constructor of a record type with eta-equality?
#[must_use]
pub fn is_eta_con(tc: &Tc<'_>, c: crate::syntax_internal::ConHeadId) -> bool {
    let name = tc.st.terms.con_head(c).name;
    let Some(def) = tc.st.def_id(name).and_then(|i| tc.st.definition(i)) else {
        return false;
    };
    let Defn::Constructor(cd) = &def.the_def else {
        return false;
    };
    let Some(ddef) = tc
        .st
        .def_id(cd.data_name)
        .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
    else {
        return false;
    };
    match &ddef.the_def {
        Defn::Record(rd) => matches!(
            rd.eta_equality,
            crate::monad::state::EtaEquality::Specified(true)
                | crate::monad::state::EtaEquality::Inferred(true)
        ),
        _ => false,
    }
}

/// `patternToTerm` for a split pattern, via the de Bruijn one.
pub fn split_pattern_to_term(tc: &mut Tc<'_>, p: &SplitPattern) -> TCM<TermId> {
    let d = from_split_pattern(p);
    crate::rules::lhs::unify::pattern_to_term(tc, &d)
}

/// `var i []`, as a term.  A convenience used by the matcher's `unDotP`.
pub fn is_var_term(tc: &Tc<'_>, v: TermId) -> Option<u32> {
    match tc.st.terms.term(v) {
        Term::Var(i, es) => {
            if tc.st.terms.elims(Tier::of(v.raw()), es).is_empty() {
                Some(i)
            } else {
                None
            }
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monad::state::TCState;
    use crate::syntax_internal::{ConHead, ConHeadId, ConPatternInfo, QNameId};
    use agda_syntax::common::{
        default_arg_info, unnamed, DataOrRecord, Induction, PatternOrCopattern,
    };

    fn a_constructor(st: &mut TCState) -> ConHeadId {
        st.terms.intern_con_head(ConHead {
            name: QNameId(1),
            data_record: DataOrRecord::IsData::<PatternOrCopattern>,
            inductive: Induction::Inductive,
            fields: Box::new([]),
        })
    }

    /// `C (C (... (C x)))`, `depth` deep.
    fn nested(depth: usize, c: ConHeadId) -> DeBruijnPattern {
        let mut p = Pattern::VarP(
            PatternInfoId(0),
            DBPatVar {
                name: underscore(),
                index: 0,
            },
        );
        for _ in 0..depth {
            p = Pattern::ConP(
                c,
                Box::new(ConPatternInfo {
                    info: PatternInfoId(0),
                    record: false,
                    fall_through: false,
                    ty: None,
                    lazy: false,
                    prio: 0,
                }),
                Box::new([Arg::new(default_arg_info(), unnamed(p))]),
            );
        }
        p
    }

    /// Run `f` on a thread with room to spare.
    ///
    /// The traversals in this module are iterative and need none of it.  The
    /// headroom is for `Pattern`'s *derived* `Drop` in `syntax_internal.rs`,
    /// which recurses once per level and is not this module's to change (see
    /// the interface request in `coverage/mod.rs`).  Without the big stack
    /// this test would measure that pre-existing recursion instead of the
    /// thing it is about.
    fn with_stack<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(f)
            .expect("spawn")
            .join()
            .expect("the test thread")
    }

    #[test]
    fn deep_patterns_convert_without_recursing() {
        with_stack(|| {
            let mut st = TCState::new();
            let c = a_constructor(&mut st);
            let p = nested(100_000, c);
            let s = to_split_pattern(&p);
            let d = from_split_pattern(&s);
            let mut a = &p;
            let mut b = &d;
            let mut n = 0usize;
            loop {
                match (a, b) {
                    (Pattern::ConP(_, _, xs), Pattern::ConP(_, _, ys)) => {
                        n += 1;
                        a = &xs[0].thing.thing;
                        b = &ys[0].thing.thing;
                    }
                    (Pattern::VarP(_, x), Pattern::VarP(_, y)) => {
                        assert_eq!(x.index, y.index);
                        break;
                    }
                    _ => panic!("shape changed at depth {n}"),
                }
            }
            assert_eq!(n, 100_000);
        });
    }

    /// Issue #708's invariant: the literals a previous match excluded must
    /// survive substitution through a variable, or the catchall branch of a
    /// literal split would look covered by the clause that produced it.
    #[test]
    fn excluded_literals_survive_substitution_through_a_variable() {
        let mut st = TCState::new();
        let l = st
            .terms
            .intern_literal(agda_syntax::literal::Literal::LitWord64(7));
        let mut tc = Tc::new(&mut st);
        let rho = SplitPatSubst::id().then_cons(var_pat(0));
        let p = Pattern::VarP(
            PatternInfoId(0),
            SplitPatVar {
                name: underscore(),
                index: 0,
                excluded_lits: vec![l],
            },
        );
        let q = rho.apply_pattern(&mut tc, &p).expect("substitute");
        match q {
            Pattern::VarP(_, x) => assert_eq!(x.excluded_lits, vec![l]),
            _ => panic!("expected a variable"),
        }
    }

    /// And they accumulate rather than replace, which is what upstream's
    /// `useExcludedLits` does (`lits ++ splitExcludedLits x`).
    #[test]
    fn excluded_literals_accumulate() {
        let mut st = TCState::new();
        let l1 = st
            .terms
            .intern_literal(agda_syntax::literal::Literal::LitWord64(1));
        let l2 = st
            .terms
            .intern_literal(agda_syntax::literal::Literal::LitWord64(2));
        let mut tc = Tc::new(&mut st);
        let target = Pattern::VarP(
            PatternInfoId(0),
            SplitPatVar {
                name: underscore(),
                index: 0,
                excluded_lits: vec![l2],
            },
        );
        let rho = SplitPatSubst::id().then_cons(target);
        let p = Pattern::VarP(
            PatternInfoId(0),
            SplitPatVar {
                name: underscore(),
                index: 0,
                excluded_lits: vec![l1],
            },
        );
        match rho.apply_pattern(&mut tc, &p).expect("substitute") {
            Pattern::VarP(_, x) => assert_eq!(x.excluded_lits, vec![l1, l2]),
            _ => panic!("expected a variable"),
        }
    }

    /// The spine is the thing that grows once per split.  A `Box`-linked list
    /// would overflow on `Drop` here; a `Vec` cannot.
    #[test]
    fn a_deep_substitution_spine_neither_recurses_nor_leaks() {
        let mut st = TCState::new();
        let mut rho = SplitPatSubst::id();
        for _ in 0..200_000 {
            rho = rho.then_wk(1);
        }
        match rho.lookup(&mut st.terms, 0).expect("lookup") {
            Pattern::VarP(_, x) => assert_eq!(x.index, 200_000),
            _ => panic!("expected a variable"),
        }
        drop(rho);
    }

    #[test]
    fn lookup_agrees_with_the_typing_rules_of_cons_and_lift() {
        let mut st = TCState::new();
        // `ρ = liftS 2 (consS p idS)` maps 0,1 to themselves and 2 to p.
        let p = var_pat(9);
        let rho = SplitPatSubst::id().then_cons(p).then_lift(2);
        for i in 0..2u32 {
            match rho.lookup(&mut st.terms, i).expect("lookup") {
                Pattern::VarP(_, x) => assert_eq!(x.index, i),
                _ => panic!(),
            }
        }
        // The payload is raised by the 2 lifted binders.
        match rho.lookup(&mut st.terms, 2).expect("lookup") {
            Pattern::VarP(_, x) => assert_eq!(x.index, 11),
            _ => panic!(),
        }
    }

    /// Raising a pattern raises the term of a dot pattern in it, not only its
    /// variables (`test/interaction/Issue3080`: a dot pattern lifted over the
    /// telescope after the split variable).
    #[test]
    fn lookup_raises_the_term_of_a_dot_pattern() {
        let mut st = TCState::new();
        let v0 = st.terms.var(Tier::Scratch, 0, &[]);
        let rho = SplitPatSubst::id()
            .then_cons(Pattern::DotP(PatternInfoId(0), v0))
            .then_lift(1);
        match rho.lookup(&mut st.terms, 1).expect("lookup") {
            Pattern::DotP(_, u) => match st.terms.view(u) {
                Term::Var(j, es) => {
                    assert_eq!(j, 1);
                    assert_eq!(es.len, 0);
                }
                _ => panic!("expected a variable"),
            },
            _ => panic!("expected a dot pattern"),
        }
    }

    #[test]
    fn is_trivial_pattern_rejects_a_bare_data_constructor() {
        let mut st = TCState::new();
        let c = a_constructor(&mut st);
        let mut tc = Tc::new(&mut st);
        let p = nested(1, c);
        // No `Definition` for the constructor, so `is_eta_con` is `false` and
        // the pattern is not trivial.  That is the conservative answer.
        assert!(!is_trivial_pattern(&mut tc, &p).expect("trivial?"));
        let v: DeBruijnPattern = Pattern::VarP(
            PatternInfoId(0),
            DBPatVar {
                name: underscore(),
                index: 0,
            },
        );
        assert!(is_trivial_pattern(&mut tc, &v).expect("trivial?"));
    }
}
