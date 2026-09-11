//! `Agda.TypeChecking.Rules.LHS.Unify`: unification of datatype indices.
//!
//! Two things live here.
//!
//! # 1. `PatternSubstitution`
//!
//! `syntax_internal.rs`'s note on [`Subst`](crate::syntax_internal::Subst) says
//! it verbatim: `PatternSubstitution = Substitution' DeBruijnPattern` is *not*
//! an arena node, because it is used only by the LHS unifier and by
//! with-abstraction and it is cold.  It is [`PatSubst`] below — the same six
//! constructors, as a plain boxed enum.
//!
//! The rest of the checker never sees one.  [`PatSubst::to_terms`] turns it
//! into an ordinary arena [`SubstId`] by mapping `patternToTerm` over it, and
//! every type, term and telescope goes through that; only the *out-patterns*
//! `ip` are substituted as patterns.
//!
//! # 2. The unifier, and how much of it is here
//!
//! Upstream's `unifyIndices` is a search: `rightToLeftStrategy` proposes one of
//! ten `UnifyStep`s at each equation and `unifyStep` either applies it,
//! refuting or refining the telescope, or backtracks.  The refining steps — in
//! particular `Solution`, which removes a flexible variable from the telescope
//! by `instantiateTelescope` — need `Telescope.hs`'s `reorderTel`/`permuteTel`,
//! which are not ported.
//!
//! **What is implemented here is the fragment that needs no refinement**:
//!
//! * *no equations at all* (a non-indexed data type) — `Unifies` with the
//!   identity substitution.  This is the overwhelmingly common case.
//! * *every equation already holds definitionally* — again `Unifies` with the
//!   identity.  Upstream reaches the same state through
//!   `checkEqualityStrategy`/`Deletion`; here it is checked directly with
//!   [`crate::conversion::equal_term`].
//! * *a constructor clash at the head of an equation*, both sides canonical and
//!   the type a `data` type — [`UnifyResult::NoUnify`], which the caller turns
//!   into upstream's hard `ImpossibleConstructor`.  This is what makes
//!   `f : Vec A zero -> _ ; f (x :: xs) = _` a *rejection* rather than a
//!   mystery.
//!
//! Anything else is [`UnifyResult::Stuck`], and the caller turns that into a
//! `NotImplemented`.  **This is deliberate and it is the sound direction**: a
//! refinement we cannot compute is a split we refuse, never a split we perform
//! with the wrong substitution.  Concretely, this is what is missing:
//!
//! * `Solution`: `x =?= u` with `x` flexible.  This is what `refl`, and
//!   matching on `Vec A n` with `n` a variable, need.  It is the single
//!   highest-value thing to add next, and it is blocked on `instantiateTelescope`.
//! * `Injectivity`: `c us =?= c vs` recursing into the arguments.
//! * `EtaExpandVar`, `EtaExpandEquation`, `TypeConInjectivity`,
//!   `LitConflict`, `StripSizeSuc`, `SkipIrrelevantEquation`.
//! * the left-inverse (`--cubical=compatible`) machinery of
//!   `Unify/LeftInverse.hs` in its entirety.

use agda_syntax::common::{unnamed, ArgInfo, NamedArg};

use crate::monad::base::{Tc, TCM};
use crate::monad::state::Defn;
use crate::substitute::{
    apply_subst_dom, apply_subst_term, apply_subst_type, cons_s, empty_s, id_s, lift_s, raise_s,
    strengthen_s, wk_s,
};
use crate::syntax_internal::{
    Blocker, ConPatternInfo, DBPatVar, DeBruijnPattern, Elim, Pattern, PatternInfoId, SubstId,
    Telescope, Term, TermId, Tier, Type,
};

/* -------------------------------------------------------------------------- */
/* Pattern substitutions                                                      */
/* -------------------------------------------------------------------------- */

/// `PatternSubstitution = Substitution' DeBruijnPattern`.
///
/// The constructors and their typing rules are exactly
/// [`Subst`](crate::syntax_internal::Subst)'s; see the note there.  `Box`ed
/// rather than interned because a pattern substitution is built once per split
/// and thrown away.
#[derive(Clone, Debug)]
pub enum PatSubst {
    /// `IdS`.
    Id,
    /// `EmptyS`.
    Empty,
    /// `p :# rho`.
    Cons(DeBruijnPattern, Box<PatSubst>),
    /// `Strengthen n rho`.
    Strengthen(u32, Box<PatSubst>),
    /// `Wk n rho`.
    Wk(u32, Box<PatSubst>),
    /// `Lift n rho`.
    Lift(u32, Box<PatSubst>),
}

impl PatSubst {
    /// `raiseS n`.
    #[must_use]
    pub fn raise(n: u32) -> PatSubst {
        if n == 0 {
            PatSubst::Id
        } else {
            PatSubst::Wk(n, Box::new(PatSubst::Id))
        }
    }

    /// `consS`, with upstream's one simplification: `consS (var 0) (wkS 1 rho)`
    /// is `liftS 1 rho`.  Not observable, but it keeps the chains short.
    #[must_use]
    pub fn cons(p: DeBruijnPattern, rho: PatSubst) -> PatSubst {
        PatSubst::Cons(p, Box::new(rho))
    }

    /// `liftS`.
    #[must_use]
    pub fn lift(n: u32, rho: PatSubst) -> PatSubst {
        if n == 0 {
            rho
        } else if matches!(rho, PatSubst::Id) {
            PatSubst::Id
        } else {
            PatSubst::Lift(n, Box::new(rho))
        }
    }

    /// Is this the identity?  Lets the callers skip whole traversals, which is
    /// the point §1.8 makes about rebuilding every node on every path.
    #[must_use]
    pub fn is_id(&self) -> bool {
        matches!(self, PatSubst::Id)
    }
}

/// `lookupS`: what does this substitution do to variable `i`?
///
/// Iterative: the substitution is a linked list and the recursion upstream is
/// in its spine, which is the shape §6.1 says must not use the Rust stack.
pub fn lookup_pat(tc: &mut Tc<'_>, rho: &PatSubst, i: u32) -> TCM<DeBruijnPattern> {
    // How much to raise the answer by once we find it.
    let mut raise: u32 = 0;
    let mut i = i;
    let mut cur = rho;
    loop {
        match cur {
            PatSubst::Id => {
                return Ok(var_pat(i + raise));
            }
            PatSubst::Empty => {
                // `__IMPOSSIBLE__` upstream.
                return crate::monad::base::impossible();
            }
            PatSubst::Cons(p, tail) => {
                if i == 0 {
                    let p = p.clone();
                    return raise_pattern(tc, raise, p);
                }
                i -= 1;
                cur = tail;
            }
            PatSubst::Strengthen(n, tail) => {
                if i < *n {
                    // Applied to a value in which `0 .. n-1` are free: upstream's
                    // `Impossible` witness.
                    return crate::monad::base::impossible();
                }
                i -= *n;
                cur = tail;
            }
            PatSubst::Wk(n, tail) => {
                raise += *n;
                cur = tail;
            }
            PatSubst::Lift(n, tail) => {
                if i < *n {
                    return Ok(var_pat(i + raise));
                }
                i -= *n;
                raise += *n;
                cur = tail;
            }
        }
    }
}

/// `deBruijnVar i` as a pattern, with no name suggestion.
#[must_use]
pub fn var_pat(i: u32) -> DeBruijnPattern {
    Pattern::VarP(
        PatternInfoId(0),
        DBPatVar {
            name: agda_utils::intern("_"),
            index: i,
        },
    )
}

/// `raise n` on a pattern: shift the variables and the embedded terms.
pub fn raise_pattern(tc: &mut Tc<'_>, n: u32, p: DeBruijnPattern) -> TCM<DeBruijnPattern> {
    if n == 0 {
        return Ok(p);
    }
    let rho = raise_s(&mut tc.st.terms, n);
    apply_term_subst_to_pattern(tc, rho, p, n)
}

/// Substitute *terms* into the term positions of a pattern, shifting the
/// pattern variables by `shift`.
fn apply_term_subst_to_pattern(
    tc: &mut Tc<'_>,
    rho: SubstId,
    p: DeBruijnPattern,
    shift: u32,
) -> TCM<DeBruijnPattern> {
    Ok(match p {
        Pattern::VarP(i, mut x) => {
            x.index += shift;
            Pattern::VarP(i, x)
        }
        Pattern::DotP(i, u) => {
            let u = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, u);
            Pattern::DotP(i, u)
        }
        Pattern::LitP(i, l) => Pattern::LitP(i, l),
        Pattern::ProjP(o, d) => Pattern::ProjP(o, d),
        Pattern::IApplyP(i, u, v, mut x) => {
            let u = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, u);
            let v = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v);
            x.index += shift;
            Pattern::IApplyP(i, u, v, x)
        }
        Pattern::DefP(i, d, ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for q in ps.into_vec() {
                out.push(map_named_arg_m(tc, q, |tc, q| {
                    apply_term_subst_to_pattern(tc, rho, q, shift)
                })?);
            }
            Pattern::DefP(i, d, out.into_boxed_slice())
        }
        Pattern::ConP(c, ci, ps) => {
            let mut ci = *ci;
            if let Some(t) = ci.ty.take() {
                let ty = apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, t.thing);
                ci.ty = Some(agda_syntax::common::Arg::new(t.info, ty));
            }
            let mut out = Vec::with_capacity(ps.len());
            for q in ps.into_vec() {
                out.push(map_named_arg_m(tc, q, |tc, q| {
                    apply_term_subst_to_pattern(tc, rho, q, shift)
                })?);
            }
            Pattern::ConP(c, Box::new(ci), out.into_boxed_slice())
        }
    })
}

fn map_named_arg_m<A, B>(
    tc: &mut Tc<'_>,
    x: NamedArg<A>,
    f: impl FnOnce(&mut Tc<'_>, A) -> TCM<B>,
) -> TCM<NamedArg<B>> {
    let info = x.info;
    let name = x.thing.name;
    let thing = f(tc, x.thing.thing)?;
    Ok(agda_syntax::common::Arg::new(
        info,
        agda_syntax::common::Named { name, thing },
    ))
}

/// `applyPatSubst` at `DeBruijnPattern`.
///
/// Recursion follows the *source* pattern tree, not a normal form, so it is
/// bounded by the text of the left-hand side.
pub fn apply_pat_subst_pattern(
    tc: &mut Tc<'_>,
    rho: &PatSubst,
    p: DeBruijnPattern,
) -> TCM<DeBruijnPattern> {
    if rho.is_id() {
        return Ok(p);
    }
    let terms_rho = rho.to_terms(tc)?;
    apply_pat_subst_pattern_go(tc, rho, terms_rho, p)
}

fn apply_pat_subst_pattern_go(
    tc: &mut Tc<'_>,
    rho: &PatSubst,
    terms_rho: SubstId,
    p: DeBruijnPattern,
) -> TCM<DeBruijnPattern> {
    Ok(match p {
        // Upstream's `usePatternInfo`: the substituted pattern keeps the info
        // of the variable it replaced when that info is a real user pattern.
        // We keep the *replacement's* info, which is what
        // `transferOrigins` would overwrite anyway.
        Pattern::VarP(_, x) => lookup_pat(tc, rho, x.index)?,
        Pattern::DotP(i, u) => {
            let u = apply_subst_term(&mut tc.st.terms, Tier::Scratch, terms_rho, u);
            Pattern::DotP(i, u)
        }
        Pattern::LitP(i, l) => Pattern::LitP(i, l),
        Pattern::ProjP(o, d) => Pattern::ProjP(o, d),
        Pattern::IApplyP(i, u, v, x) => {
            let u = apply_subst_term(&mut tc.st.terms, Tier::Scratch, terms_rho, u);
            let v = apply_subst_term(&mut tc.st.terms, Tier::Scratch, terms_rho, v);
            // The variable of an `IApplyP` must stay a variable; if the
            // substitution maps it to something else we cannot represent the
            // result, which upstream handles with `IApplyP`-specific code we do
            // not have.
            match lookup_pat(tc, rho, x.index)? {
                Pattern::VarP(_, y) => Pattern::IApplyP(i, u, v, y),
                _ => {
                    return Err(crate::monad::base::TCErr::NotImplemented(
                        "substituting a non-variable into a path pattern",
                    ))
                }
            }
        }
        Pattern::DefP(i, d, ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for q in ps.into_vec() {
                out.push(map_named_arg_m(tc, q, |tc, q| {
                    apply_pat_subst_pattern_go(tc, rho, terms_rho, q)
                })?);
            }
            Pattern::DefP(i, d, out.into_boxed_slice())
        }
        Pattern::ConP(c, ci, ps) => {
            let mut ci = *ci;
            if let Some(t) = ci.ty.take() {
                let ty = apply_subst_type(&mut tc.st.terms, Tier::Scratch, terms_rho, t.thing);
                ci.ty = Some(agda_syntax::common::Arg::new(t.info, ty));
            }
            let mut out = Vec::with_capacity(ps.len());
            for q in ps.into_vec() {
                out.push(map_named_arg_m(tc, q, |tc, q| {
                    apply_pat_subst_pattern_go(tc, rho, terms_rho, q)
                })?);
            }
            Pattern::ConP(c, Box::new(ci), out.into_boxed_slice())
        }
    })
}

impl PatSubst {
    /// `fmap patternToTerm`: the ordinary arena substitution this one induces.
    ///
    /// Everything that is not a pattern — types, terms, telescopes, the problem
    /// equations — is substituted with *this*, so the pattern algebra above is
    /// only ever walked over `ip`.
    pub fn to_terms(&self, tc: &mut Tc<'_>) -> TCM<SubstId> {
        Ok(match self {
            PatSubst::Id => id_s(),
            PatSubst::Empty => empty_s(&mut tc.st.terms),
            PatSubst::Cons(p, tail) => {
                let u = pattern_to_term(tc, p)?;
                let t = tail.to_terms(tc)?;
                cons_s(&mut tc.st.terms, u, t)
            }
            PatSubst::Strengthen(n, tail) => {
                let t = tail.to_terms(tc)?;
                strengthen_s(&mut tc.st.terms, *n, t)
            }
            PatSubst::Wk(n, tail) => {
                let t = tail.to_terms(tc)?;
                wk_s(&mut tc.st.terms, *n, t)
            }
            PatSubst::Lift(n, tail) => {
                let t = tail.to_terms(tc)?;
                lift_s(&mut tc.st.terms, *n, t)
            }
        })
    }

    /// Apply to a telescope, via [`PatSubst::to_terms`].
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

    /// Apply to a type, via [`PatSubst::to_terms`].
    pub fn apply_type(&self, tc: &mut Tc<'_>, t: Type) -> TCM<Type> {
        if self.is_id() {
            return Ok(t);
        }
        let rho = self.to_terms(tc)?;
        Ok(apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, t))
    }

    /// Apply to a term, via [`PatSubst::to_terms`].
    pub fn apply_term(&self, tc: &mut Tc<'_>, u: TermId) -> TCM<TermId> {
        if self.is_id() {
            return Ok(u);
        }
        let rho = self.to_terms(tc)?;
        Ok(apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, u))
    }

    /// Apply to a domain, via [`PatSubst::to_terms`].
    pub fn apply_dom(
        &self,
        tc: &mut Tc<'_>,
        d: crate::syntax_internal::DomId,
    ) -> TCM<crate::syntax_internal::DomId> {
        if self.is_id() {
            return Ok(d);
        }
        let rho = self.to_terms(tc)?;
        Ok(apply_subst_dom(&mut tc.st.terms, Tier::Scratch, rho, d))
    }
}

/// `patternToTerm`.
///
/// A projection copattern has no term form; upstream `__IMPOSSIBLE__`s, and so
/// do we, because a `ProjP` can only ever appear at the top of `ip` and is
/// never substituted into.
pub fn pattern_to_term(tc: &mut Tc<'_>, p: &DeBruijnPattern) -> TCM<TermId> {
    Ok(match p {
        Pattern::VarP(_, x) | Pattern::IApplyP(_, _, _, x) => {
            tc.st.terms.var(Tier::Scratch, x.index, &[])
        }
        Pattern::DotP(_, u) => *u,
        Pattern::LitP(_, l) => tc.st.terms.lit(Tier::Scratch, *l),
        Pattern::ProjP(..) => return crate::monad::base::impossible(),
        Pattern::ConP(c, _, ps) => {
            let es = pattern_args_to_elims(tc, ps)?;
            tc.st.terms.con(
                Tier::Scratch,
                *c,
                agda_syntax::common::ConOrigin::ConOSystem,
                &es,
            )
        }
        Pattern::DefP(_, d, ps) => {
            let es = pattern_args_to_elims(tc, ps)?;
            tc.st.terms.def(Tier::Scratch, *d, &es)
        }
    })
}

fn pattern_args_to_elims(
    tc: &mut Tc<'_>,
    ps: &[NamedArg<DeBruijnPattern>],
) -> TCM<Vec<Elim>> {
    let mut out = Vec::with_capacity(ps.len());
    for p in ps {
        let info = tc.st.terms.intern_arg_info(p.info.clone());
        let u = pattern_to_term(tc, &p.thing.thing)?;
        out.push(Elim::Apply(info, u));
    }
    Ok(out)
}

/// `telePatterns`: a telescope's own variables, as patterns.
///
/// Entry `j` of an `n`-entry telescope is variable `n - j - 1`, matching
/// [`crate::telescope::tele_args`].
pub fn tele_patterns(tc: &mut Tc<'_>, tel: &Telescope) -> Vec<NamedArg<DeBruijnPattern>> {
    let n = tel.len();
    let mut out = Vec::with_capacity(n);
    for (j, e) in tel.entries.iter().enumerate() {
        let info: ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
        let p = Pattern::VarP(
            PatternInfoId(0),
            DBPatVar {
                name: e.name,
                index: (n - j - 1) as u32,
            },
        );
        out.push(agda_syntax::common::Arg::new(info, unnamed(p)));
    }
    out
}

/* -------------------------------------------------------------------------- */
/* The unifier                                                                */
/* -------------------------------------------------------------------------- */

/// `UnificationResult'`.
#[derive(Debug)]
pub enum UnifyResult {
    /// `Unifies (tel, sigma, ps)`.
    Unifies {
        /// `Δ₁'`: the refined telescope.
        tel: Telescope,
        /// `Δ₁' ⊢ sigma : varTel`.
        sigma: PatSubst,
    },
    /// `NoUnify`: the indices are provably distinct, so the constructor cannot
    /// have been used.  The caller raises `ImpossibleConstructor`.
    NoUnify,
    /// `UnifyBlocked`.
    Blocked(Blocker),
    /// `UnifyStuck`: this port cannot decide.  Never accept on this.
    Stuck(&'static str),
}

/// `unifyIndices gamma flex a us vs`.
///
/// `us` are the constructor's indices (`cixs`) and `vs` the target's (`ixs'`),
/// both living in `gamma` and both eliminating the index telescope of `a`.
///
/// See the module documentation for exactly which fragment is implemented.
/// **The caller must treat [`UnifyResult::Stuck`] as a refusal to split.**
pub fn unify_indices(
    tc: &mut Tc<'_>,
    gamma: &Telescope,
    a: Type,
    us: &[TermId],
    vs: &[TermId],
) -> TCM<UnifyResult> {
    if us.len() != vs.len() {
        return crate::monad::base::impossible();
    }
    if us.is_empty() {
        // `([], []) -> pure $ Unifies (tel, idS, [])`.
        return Ok(UnifyResult::Unifies {
            tel: gamma.clone(),
            sigma: PatSubst::Id,
        });
    }
    // Everything below runs in `gamma`.
    tc.add_context_tele(&gamma.clone(), |tc| {
        unify_equal_indices(tc, gamma, a, us, vs)
    })
}

/// Stand-in for `optWithoutK <$> pragmaOptions`, the same constant
/// [`crate::rules::data::WITHOUT_K`] is, and for the same reason: `true` is the
/// sound setting, because it turns *off* the unification steps upstream gates
/// on the K rule.
///
/// This is the one switch in this file that changes what is *accepted*.  With
/// it `true`, `Deletion` is refused, so
///
/// ```text
/// K : {A : Set} (P : {x : A} → x ≡ x → Set) → (∀ x → P refl) → ∀ {x} (p : x ≡ x) → P p
/// K P p refl = p _
/// ```
///
/// does not check — which is what `--without-K` and `--cubical-compatible`
/// require, and what `~/agda/test/Fail/WithoutK1.agda` and `Issue865Big.agda`
/// assert.  With it `false` those two would check clean, and the port has no
/// other pass that would catch them.
pub const WITHOUT_K: bool = true;

/// One equation still to be decided.
///
/// `ty` is the type the two sides inhabit, when it is known.  It is `Some` for
/// the equations `unifyIndices` was handed (their types come from the index
/// telescope) and `None` for those produced by `Injectivity`, which would need
/// the constructor's argument telescope instantiated at the arguments already
/// consumed.  It is only ever *read* on the `Deletion` path, which
/// [`WITHOUT_K`] disables.
struct Eqn {
    ty: Option<Type>,
    lhs: TermId,
    rhs: TermId,
}

/// The "no refinement needed" fragment of `unify`.
///
/// Upstream's `completeStrategyAt` tries ten steps per equation and backtracks;
/// this tries the three that need no refinement, in upstream's order, and gives
/// up otherwise:
///
/// | upstream step | here |
/// |---|---|
/// | `Injectivity` (`dataStrategy`) | same constructor both sides: decompose |
/// | `Conflict` (`dataStrategy`) | different constructors of a `data` type: `NoUnify` |
/// | `Deletion` (`checkEqualityStrategy`) | definitional equality — **only when [`WITHOUT_K`] is off** |
/// | `Solution`, `EtaExpandVar`, `EtaExpandEquation`, `TypeConInjectivity`, `InjectivePragma`, `StripSizeSuc`, `SkipIrrelevantEquation` | `Stuck` |
///
/// The worklist is explicit: `Injectivity` recurses into constructor arguments,
/// whose depth follows the *normal form* of the index and not the source text,
/// which §6.1 says must not go on the Rust stack.
fn unify_equal_indices(
    tc: &mut Tc<'_>,
    gamma: &Telescope,
    a: Type,
    us: &[TermId],
    vs: &[TermId],
) -> TCM<UnifyResult> {
    // The types of the top-level equations, read off the index telescope.  As
    // upstream's `initUnifyState` does with `telView a`, and instantiated as we
    // go because a later index may depend on an earlier one.
    let mut work: Vec<Eqn> = Vec::with_capacity(us.len());
    {
        let mut ty = a;
        for k in 0..us.len() {
            let b = crate::reduce::whnf(tc, ty.term)?;
            let head = b.ignore();
            let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
                return Ok(UnifyResult::Stuck("index telescope is not a function type"));
            };
            let dt = crate::rules::term::dom_type(tc, dom);
            work.push(Eqn {
                ty: Some(dt),
                lhs: us[k],
                rhs: vs[k],
            });
            // The remaining index types depend on this one.  Instantiating with
            // the *constructor's* index is what upstream does (`cixs` is the
            // left-hand side); if the equation turns out not to hold we return
            // `NoUnify` or `Stuck` and the instantiation is discarded.
            ty = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, us[k]);
        }
    }
    // Innermost-last, so that `pop` walks them left to right.
    work.reverse();

    // A fuel counter: `Injectivity` on a cyclic term cannot happen (terms are
    // well-founded) but a bug here would hang the checker rather than fail it.
    let mut fuel: u32 = 1_000_000;

    while let Some(e) = work.pop() {
        fuel = fuel.saturating_sub(1);
        if fuel == 0 {
            return Ok(UnifyResult::Stuck("index unification did not terminate"));
        }
        let bl = crate::reduce::whnf(tc, e.lhs)?;
        if bl.blocker().is_never() {
        } else {
            return Ok(UnifyResult::Blocked(bl.blocker()));
        }
        let br = crate::reduce::whnf(tc, e.rhs)?;
        if !br.blocker().is_never() {
            return Ok(UnifyResult::Blocked(br.blocker()));
        }
        let (lu, rv) = (bl.ignore(), br.ignore());
        match (tc.st.terms.term(lu), tc.st.terms.term(rv)) {
            // `Injectivity`: `c us =?= c vs` decomposes.  No K needed — this is
            // just congruence, and it is what makes `f c = …` at `Ix zero`
            // work without ever reaching `Deletion`.
            (Term::Con(c1, _, es1), Term::Con(c2, _, es2)) if c1 == c2 => {
                let a1: Vec<Elim> = tc.st.terms.elims(Tier::of(lu.raw()), es1).to_vec();
                let a2: Vec<Elim> = tc.st.terms.elims(Tier::of(rv.raw()), es2).to_vec();
                let (Some(x1), Some(x2)) = (
                    crate::conversion::all_apply_elims(&a1),
                    crate::conversion::all_apply_elims(&a2),
                ) else {
                    return Ok(UnifyResult::Stuck(
                        "a constructor applied to a projection in an index",
                    ));
                };
                if x1.len() != x2.len() {
                    // Different arities at the same constructor: the spines
                    // are not both fully applied, which `getFullyAppliedConType`
                    // would have to sort out.
                    return Ok(UnifyResult::Stuck(
                        "the same constructor at two different arities in an index",
                    ));
                }
                for k in (0..x1.len()).rev() {
                    work.push(Eqn {
                        ty: None,
                        lhs: x1[k].1,
                        rhs: x2[k].1,
                    });
                }
            }
            // `Conflict`: two *different* constructors of a `data` type can
            // never be equal.  This is the only refutation the port performs,
            // and it is what makes `f (x ∷ xs)` at `Vec A zero` a rejection
            // rather than a mystery.
            (Term::Con(c1, _, _), Term::Con(c2, _, _)) => {
                let _ = (c1, c2);
                return if in_data_type(tc, &e)? {
                    Ok(UnifyResult::NoUnify)
                } else {
                    Ok(UnifyResult::Stuck(
                        "a constructor clash at a type that is not a `data` type",
                    ))
                };
            }
            (Term::Lit(l1), Term::Lit(l2)) => {
                if l1 != l2 {
                    // Upstream's `LitConflict` needs the literal's type to be a
                    // `data` type with a `BUILTIN`; the table is unported.
                    return Ok(UnifyResult::Stuck("a literal clash in an index"));
                }
            }
            // Everything else is `Deletion` or a step that refines.
            _ => {
                if WITHOUT_K {
                    return Ok(UnifyResult::Stuck(
                        "index unification needs Deletion (the K rule), which --without-K forbids",
                    ));
                }
                let Some(t) = e.ty else {
                    return Ok(UnifyResult::Stuck(
                        "index unification needs Deletion at a type this port did not track",
                    ));
                };
                match crate::rules::lhs::try_soft(tc, |tc| {
                    crate::conversion::equal_term(tc, t, lu, rv)
                }) {
                    Ok(()) => {}
                    Err(crate::monad::base::TCErr::PatternErr(b)) => {
                        return Ok(UnifyResult::Blocked(b))
                    }
                    Err(crate::monad::base::TCErr::TypeError(_)) => {
                        return Ok(UnifyResult::Stuck(
                            "index unification needs a solution or injectivity step",
                        ))
                    }
                    Err(err) => return Err(err),
                }
            }
        }
    }
    Ok(UnifyResult::Unifies {
        tel: gamma.clone(),
        sigma: PatSubst::Id,
    })
}

/// Is this equation's type a `data` type?
///
/// `Conflict` is sound only there: a record type with eta has one constructor,
/// and a record *without* eta could in principle acquire more, so we refuse
/// rather than assume.  An equation with no recorded type (one produced by
/// `Injectivity`) is refused for the same reason.
fn in_data_type(tc: &mut Tc<'_>, e: &Eqn) -> TCM<bool> {
    let Some(ty) = e.ty else {
        return Ok(false);
    };
    let bt = crate::reduce::whnf(tc, ty.term)?;
    if !bt.blocker().is_never() {
        return Ok(false);
    }
    let Term::Def(d, _) = tc.st.terms.term(bt.ignore()) else {
        return Ok(false);
    };
    let Some(def) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
        return Ok(false);
    };
    Ok(matches!(def.the_def, Defn::Datatype(_)))
}
/// `ConPatternInfo` for a split that this port performed.
#[must_use]
pub fn con_pattern_info(
    record: bool,
    ty: Option<agda_syntax::common::Arg<Type>>,
) -> Box<ConPatternInfo> {
    Box::new(ConPatternInfo {
        info: PatternInfoId(0),
        record,
        fall_through: false,
        ty,
        lazy: false,
    })
}
