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
//! Upstream's `unifyIndices` is a search, and so is this one.  The state is
//! upstream's `UnifyState` ([`UState`]: `varTel`, and an equation
//! *telescope* `eqTel` whose entries may mention earlier equation variables,
//! with `eqLHS`/`eqRHS` in `varTel`).  [`unify`] is `unify s
//! rightToLeftStrategy`: at the last equation first, it asks each strategy of
//! `completeStrategyAt` in turn for proposals ([`propose`]), applies them with
//! [`unify_step`], and keeps upstream's `tryUnifyStep` fallback — the first
//! proposal that `Unifies` or ends in `NoUnify` wins, and only when every
//! proposal at every equation fails is the result `UnifyBlocked` (if any was)
//! or `UnifyStuck`.  `isHom` guards `Solution`, `Deletion` and `LitConflict`
//! exactly as upstream, so a heterogeneous equation (`Succeed/Issue1071`) is
//! passed over until solving another one makes it homogeneous.
//!
//! The steps:
//!
//! * **`Solution`** — `x =?= u` with `x` flexible.  It removes `x` from the
//!   telescope with [`instantiate_telescope`] and records the refinement in the
//!   returned [`PatSubst`], so a solved index becomes a dot pattern.
//!   `--without-K` does *not* gate it; what `--without-K` forbids is
//!   `Deletion`, and the line that keeps the two apart is
//!   `basicUnifyStrategy`'s `i == j -> mzero` — without it, `K` would be
//!   derivable.  `RetryNormalised` is ported.
//! * **`Injectivity`** — `c us =?= c vs`, **with** the higher-dimensional
//!   unification of `Unify.hs:551` ([`injectivity_step`]), and its
//!   `unless withoutK` fallback.
//! * **`Conflict`**, **`Cycle`**, **`LitConflict`** — the three refutations,
//!   [`UnifyResult::NoUnify`].  `Conflict` and `Cycle` refuse at a HIT
//!   (`consOfHIT`), and `dataStrategy` only proposes them at a `data` or
//!   `record` type in `Set`/`SSet`/`Setω`.
//! * **`Deletion`** — definitional equality (decided as `pureConversion`
//!   would), refused exactly when [`KRule`] says `--without-K` is in force and
//!   the split is not on a strict (`SSet`) data type.
//! * **`SkipIrrelevantEquation`** — an equation at an irrelevant or `Prop`
//!   type is dropped, never refuted.  Before this was ported the unifier
//!   answered `Conflict` there, which was a coverage wrong accept
//!   (`scripts/unify-strategy-oracle.sh`, `RejIrrelevantIndexConflict`).
//! * **`EtaExpandVar`** — a variable of eta record type facing a projection of
//!   itself, a record constructor, or (here: a fieldless record) a singleton,
//!   is expanded into its fields ([`expand_telescope_var`]).
//! * **`EtaExpandEquation`** — an equation at an eta record type with a record
//!   constructor on one side (or at a fieldless record) is split into one
//!   equation per field (`Succeed/Issue455`).
//!
//! A search that ends stuck is [`UnifyResult::UnificationStuck`] when
//! [`incomplete_at`] certifies, state by state, that none of the gaps below
//! could have given upstream a proposal this port lacks — upstream is then
//! stuck too, and the LHS checker raises its soft
//! `SplitError.UnificationStuck` (`Rules/LHS.hs:1505`).  Otherwise it is
//! [`UnifyResult::Stuck`], which callers turn into a `NotImplemented`.  **That
//! is the sound direction**: a refinement we cannot compute is a split we
//! refuse, never a split we perform with the wrong substitution.  Still
//! missing:
//!
//! * the strategies `injectivePragmaStrategy` and `injectiveTypeConStrategy`
//!   (`TypeConInjectivity`), and `simplifySizesStrategy` (`StripSizeSuc`,
//!   sized types being out of ragda's scope).  Each only *adds* proposals.
//! * `isEtaVar`'s eta-record case (its variable and `Pi` cases are here),
//!   `forceNotFree` before the cycle check, `usesCopatterns` in
//!   `etaExpandEquationStrategy`, and `isSingletonRecord` beyond a record with
//!   no fields — all under-approximations.
//! * `patternBindingForcedVars` beyond `dotP` (the forcing analysis is
//!   unported; [`has_forced_arguments`] is the guard that keeps that
//!   assumption honest).
//! * the unification *proof* (`unifyProof`, `ps`) and the left-inverse
//!   (`--cubical=compatible`) machinery of `Unify/LeftInverse.hs` in its
//!   entirety.  No caller here reads either.

use agda_syntax::common::{unnamed, ArgInfo, NamedArg};

use crate::monad::base::{Tc, TCM};
use crate::monad::state::{Defn, IsForced};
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
        } else if let PatSubst::Lift(m, tail) = rho {
            PatSubst::Lift(n + m, tail)
        } else {
            PatSubst::Lift(n, Box::new(rho))
        }
    }

    /// `wkS`.
    #[must_use]
    pub fn wk(n: u32, rho: PatSubst) -> PatSubst {
        if n == 0 {
            rho
        } else {
            match rho {
                PatSubst::Wk(m, tail) => PatSubst::Wk(n + m, tail),
                PatSubst::Empty => PatSubst::Empty,
                rho => PatSubst::Wk(n, Box::new(rho)),
            }
        }
    }

    /// `Strengthen err n`.
    #[must_use]
    pub fn strengthen(n: u32, rho: PatSubst) -> PatSubst {
        if n == 0 {
            rho
        } else {
            PatSubst::Strengthen(n, Box::new(rho))
        }
    }

    /// `singletonS n u`: replace de Bruijn index `n` by `u`, leaving `0..n-1`
    /// alone and strengthening everything above.
    ///
    /// ```haskell
    /// singletonS n u = map deBruijnVar [0..n-1] ++# consS u (raiseS n)
    /// ```
    #[must_use]
    pub fn singleton(n: u32, u: DeBruijnPattern) -> PatSubst {
        let mut out = PatSubst::cons(u, PatSubst::raise(n));
        for i in (0..n).rev() {
            out = PatSubst::cons(var_pat(i), out);
        }
        out
    }

    /// `renaming`: the pattern substitution a permutation of de Bruijn
    /// *indices* induces.  The term-level twin is
    /// [`crate::telescope::renaming`]; see its documentation for the shape.
    #[must_use]
    pub fn renaming(p: &agda_utils::Permutation) -> PatSubst {
        let gamma = p.inverse_permute_fn(|i| i);
        let mut acc = PatSubst::raise(p.size() as u32);
        let mut run: u32 = 0;
        for slot in gamma.iter().copied().rev() {
            match slot {
                None => run += 1,
                Some(i) => {
                    acc = PatSubst::strengthen(run, acc);
                    run = 0;
                    acc = PatSubst::cons(var_pat(i as u32), acc);
                }
            }
        }
        PatSubst::strengthen(run, acc)
    }

    /// `dropS n rho`: `Γ ⊢ rho : Δ, Ψ` with `|Ψ| = n` becomes `Γ ⊢ _ : Δ`.
    ///
    /// This is also the first component of upstream's `splitS n rho`, which is
    /// how `Rules/LHS.hs` splits `ρ₀` into `ρ₁` and `ρ₂`; the second component
    /// is only used for debug output there.
    ///
    /// Iterative: upstream's `wkS m $ dropS n rho` wraps *after* recursing, so
    /// the pending weakenings are accumulated in a counter rather than on the
    /// Rust stack.  `wkS a (wkS b x) = wkS (a+b) x`, so the order in which they
    /// are collected does not matter.
    pub fn drop(n: u32, rho: PatSubst) -> TCM<PatSubst> {
        let mut pending: u32 = 0;
        let mut n = n;
        let mut cur = rho;
        loop {
            if n == 0 {
                return Ok(PatSubst::wk(pending, cur));
            }
            match cur {
                PatSubst::Id => return Ok(PatSubst::wk(pending, PatSubst::raise(n))),
                PatSubst::Empty => return crate::monad::base::impossible(),
                PatSubst::Cons(_, tail) => {
                    n -= 1;
                    cur = *tail;
                }
                PatSubst::Wk(m, tail) => {
                    pending += m;
                    cur = *tail;
                }
                PatSubst::Lift(m, tail) => {
                    if n > m {
                        pending += m;
                        n -= m;
                        cur = *tail;
                    } else {
                        return Ok(PatSubst::wk(
                            pending + n,
                            PatSubst::lift(m - n, *tail),
                        ));
                    }
                }
                PatSubst::Strengthen(m, tail) => {
                    if n < m {
                        return Ok(PatSubst::wk(pending, PatSubst::strengthen(m - n, *tail)));
                    }
                    n -= m;
                    cur = *tail;
                }
            }
        }
    }

    /// Is this the identity?  Lets the callers skip whole traversals, which
    /// avoids rebuilding every node on every path.
    #[must_use]
    pub fn is_id(&self) -> bool {
        matches!(self, PatSubst::Id)
    }
}

/// `composeS`: `applySubst (rho `composeS` sgm) v == applySubst rho (applySubst sgm v)`.
///
/// Iterative for the same reason [`PatSubst::drop`] is: upstream recurses down
/// `sgm`'s spine and rebuilds on the way out, and a substitution spine is as
/// long as the context.  The prefix constructors are collected in a `Vec` and
/// replayed in reverse.
pub fn compose_pat_subst(tc: &mut Tc<'_>, rho: PatSubst, sgm: PatSubst) -> TCM<PatSubst> {
    enum Pre {
        C(DeBruijnPattern),
        S(u32),
    }
    let mut pre: Vec<Pre> = Vec::new();
    let mut rho = rho;
    let mut sgm = sgm;
    let tail = loop {
        if sgm.is_id() {
            break rho;
        }
        if rho.is_id() {
            break sgm;
        }
        let cur = std::mem::replace(&mut sgm, PatSubst::Id);
        match cur {
            // `sgm.is_id()` was checked above.
            PatSubst::Id => return crate::monad::base::impossible(),
            PatSubst::Empty => break PatSubst::Empty,
            PatSubst::Wk(n, s) => {
                rho = PatSubst::drop(n, rho)?;
                sgm = *s;
            }
            PatSubst::Cons(u, s) => {
                let u = apply_pat_subst_pattern(tc, &rho, u)?;
                pre.push(Pre::C(u));
                sgm = *s;
            }
            PatSubst::Strengthen(n, s) => {
                pre.push(Pre::S(n));
                sgm = *s;
            }
            PatSubst::Lift(n, s) => {
                if n == 0 {
                    return crate::monad::base::impossible();
                }
                let r = std::mem::replace(&mut rho, PatSubst::Id);
                match r {
                    PatSubst::Cons(u, r) => {
                        pre.push(Pre::C(u));
                        rho = *r;
                        sgm = PatSubst::lift(n - 1, *s);
                    }
                    r => {
                        let u = lookup_pat(tc, &r, 0)?;
                        rho = r;
                        pre.push(Pre::C(u));
                        sgm = PatSubst::wk(1, PatSubst::lift(n - 1, *s));
                    }
                }
            }
        }
    };
    let mut out = tail;
    for p in pre.into_iter().rev() {
        out = match p {
            Pre::C(u) => PatSubst::cons(u, out),
            Pre::S(n) => PatSubst::strengthen(n, out),
        };
    }
    Ok(out)
}

/// `lookupS`: what does this substitution do to variable `i`?
///
/// Iterative: the substitution is a linked list and the recursion upstream is
/// in its spine, which is the shape that must not use the Rust stack.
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
pub(crate) fn apply_term_subst_to_pattern(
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
                Pattern::VarP(_, y) | Pattern::IApplyP(_, _, _, y) => Pattern::IApplyP(i, u, v, y),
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
        // `patternToElim (Arg ai (IApplyP o t u x)) = IApply t u $ var $
        // dbPatVarIndex x`: a path constructor's interval argument is an
        // `IApply`, carrying the boundary `reduceIApply` reads -- so the term
        // a pattern `loop i` stands for is `loop {base} {base} @ i`, and
        // `loop i0` reduces to `base`.  An `Apply` there would lose that.
        if let Pattern::IApplyP(_, t, u, x) = &p.thing.thing {
            let v = tc.st.terms.var(Tier::Scratch, x.index, &[]);
            out.push(Elim::IApply(*t, *u, v));
            continue;
        }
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

/// `telePatterns tel boundary`: [`tele_patterns`], with every variable the
/// boundary mentions made an `IApplyP` carrying its endpoints.
///
/// ```haskell
/// telePatterns' f tel boundary = recurse $ f tel
///   where
///     recurse = (fmap . fmap . fmap) updateVar
///     matchVar x = snd <$> List.find ((x ==) . fst) (theBoundary boundary)
///     updateVar x = case matchVar (dbPatVarIndex x) of
///       Nothing    -> VarP defaultPatternInfo x
///       Just (t,u) -> IApplyP defaultPatternInfo t u x
/// ```
pub fn tele_patterns_boundary(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    boundary: &[(u32, TermId, TermId)],
) -> Vec<NamedArg<DeBruijnPattern>> {
    let mut out = tele_patterns(tc, tel);
    for a in out.iter_mut() {
        if let Pattern::VarP(i, x) = a.thing.thing {
            if let Some((_, t, u)) = boundary.iter().find(|(k, _, _)| *k == x.index) {
                a.thing.thing = Pattern::IApplyP(i, *t, *u, x);
            }
        }
    }
    out
}

/* -------------------------------------------------------------------------- */
/* instantiateTelescope                                                       */
/* -------------------------------------------------------------------------- */

/// `Telescope.hs`'s `instantiateTelescope tel k p`.
///
/// Instantiate the variable at de Bruijn **level** `k` with the pattern `p`,
/// returning the shortened telescope `Γ'` and `Γ' ⊢ σ : Γ`.  `None` — upstream's
/// `Nothing` — means `p` depends, directly or indirectly, on the variable being
/// instantiated: a cycle, which no substitution can solve.
///
/// # Why it lives here and not in [`crate::telescope`]
///
/// It is the only function in `Telescope.hs` whose result is a
/// `PatternSubstitution`, and [`PatSubst`] is deliberately *not* an arena node
/// (see the module header).  Putting it here keeps `telescope.rs` free of the
/// pattern algebra; the two halves it needs from `Telescope.hs` —
/// [`crate::telescope::var_dependencies`] and
/// [`crate::telescope::var_dependents`] — are ported there, in place.
///
/// # Deviation from the Haskell original
///
/// Upstream returns the reordering permutation as a third component, which
/// `solveVar` uses to `permuteFlex` the flexible-variable list.  Every caller in
/// this port passes "all variables are flexible" (upstream's `allFlexVars`, at
/// both `Rules/LHS.hs:1469` and `Coverage.hs:1018`), and permuting a list that
/// is already everything gives everything, so the permutation is not returned.
/// For `solutionStep`'s `UnifyRecursiveEq` (`Unify.hs:913`): is variable `j`
/// (a de Bruijn index into `tel`) certainly in `varDependencies tel
/// (freeVarSet u)`, the set [`instantiate_telescope`] refuses on?
///
/// The same closure, but each step reads only the occurrences *outside* the
/// sort annotations of types (`freeVarMapIgnoreAnn`).  Those are a subset of
/// upstream's, and they survive any normalisation of the annotations, which
/// is where this port's `normalise` is weaker than upstream's (it leaves the
/// annotations of a `Pi` alone).  So `true` here means upstream's normalised
/// problem has the dependency too; `false` decides nothing.
fn recursive_eq_certain(tc: &mut Tc<'_>, tel: &Telescope, j: u32, u: TermId) -> bool {
    let n = tel.len();
    let flat = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, tel);
    let mut seen: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    let mut work: Vec<u32> = crate::free::free_var_map_ignore_ann(&mut tc.st.terms, &u)
        .iter()
        .map(|(x, _)| *x)
        .collect();
    while let Some(x) = work.pop() {
        // "Ignore all deps outside the telescope."
        if x as usize >= n || !seen.insert(x) {
            continue;
        }
        if x == j {
            return true;
        }
        let d = flat[n - 1 - x as usize];
        work.extend(crate::free::free_var_map_ignore_ann(&mut tc.st.terms, &d).iter().map(|(y, _)| *y));
    }
    false
}

pub fn instantiate_telescope(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    k: usize,
    p: &DeBruijnPattern,
) -> TCM<Option<(Telescope, PatSubst, agda_utils::Permutation)>> {
    use std::collections::BTreeSet;
    let n = tel.len();
    if k >= n {
        return crate::monad::base::impossible();
    }
    // `j = n-1-k`, the de Bruijn index of the variable being instantiated.
    let j = n - 1 - k;
    let names: Vec<agda_utils::Symbol> = tel.entries.iter().map(|e| e.name).collect();
    let ts0 = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, tel);
    let u = pattern_to_term(tc, p)?;

    // `is0`: the part of Γ needed to type `u`.
    let fvs: BTreeSet<u32> = crate::free::free_var_map(&mut tc.st.terms, &u)
        .iter()
        .map(|(x, _)| *x)
        .collect();
    let is0 = crate::telescope::var_dependencies(&mut tc.st.terms, tel, &fvs);
    // "if u depends on var j, we cannot instantiate".
    if is0.contains(&(j as u32)) {
        return Ok(None);
    }
    // `is1`: the part of Γ that depends on variable `j`.
    let is1 = {
        let mut s = BTreeSet::new();
        s.insert(j as u32);
        crate::telescope::var_dependents(&mut tc.st.terms, tel, &s)
    };
    // `lasti`: the last (rightmost) variable of `is0`.
    let lasti = is0.iter().next().copied().map_or(n, |x| x as usize);
    // "we move each variable in is1 to the right until it comes after all
    //  variables in is0 (i.e. after lasti)".
    let mut deps: Vec<usize> = Vec::new();
    let mut rest: Vec<usize> = Vec::new();
    for i in (lasti..n).rev() {
        if is1.contains(&(i as u32)) {
            deps.push(i);
        } else {
            rest.push(i);
        }
    }
    // `is = reverse $ bs ++ as ++ downFrom lasti`.
    let mut is: Vec<usize> = Vec::with_capacity(n);
    is.extend(rest);
    is.extend(deps);
    is.extend((0..lasti).rev());
    is.reverse();
    debug_assert_eq!(is.len(), n);
    let perm = agda_utils::Permutation::new(n, is);

    // `perm'` on indices, `permL'` on levels.
    let perm2 = perm.delete(j);
    let perm_l = perm2.reverse();
    let Some(jp) = perm.lookup_reverse(j) else {
        return crate::monad::base::impossible();
    };
    // `p1 = renameP impossible perm' p`, i.e. `Γ' ⊢ p1 : A'`.
    let p1 = apply_pat_subst_pattern(tc, &PatSubst::renaming(&perm2), p.clone())?;
    // `sigma = singletonS j' p1 `composeS` renaming impossible perm`.
    let sigma = compose_pat_subst(
        tc,
        PatSubst::singleton(jp as u32, p1),
        PatSubst::renaming(&perm),
    )?;

    let mut ts_sub = Vec::with_capacity(ts0.len());
    for d in ts0 {
        ts_sub.push(sigma.apply_dom(tc, d)?);
    }
    let ts1 = perm_l.permute(&ts_sub);
    let names1 = perm_l.permute(&names);
    let tel1 = crate::telescope::unflatten_tel(&mut tc.st.terms, Tier::Scratch, &names1, &ts1);
    // `(tel', sigma, reverseP perm)`: the reordering, on de Bruijn levels.
    Ok(Some((tel1, sigma, perm.reverse())))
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
        /// The log `getTauInv` hands to `buildLeftInverse`; `None` when it
        /// was not kept (not `--cubical-compatible`, a nested search, or no
        /// equations at all: upstream's `([], [])` case answers `Right (idS,
        /// raiseS 1)` there, which no caller reads, since `unifyInfo` needs
        /// `not (null conIxs)`).
        log: Option<Box<UnifyLog>>,
    },
    /// `NoUnify`: the indices are provably distinct, so the constructor cannot
    /// have been used.  The caller raises `ImpossibleConstructor`.
    NoUnify(crate::monad::base::NegativeUnification),
    /// `UnifyBlocked`.
    Blocked(Blocker),
    /// This port cannot decide: either the search ended in `UnifyStuck` but
    /// some state on the way had a proposal upstream might make and this port
    /// does not (see [`incomplete_at`]), or a step refused for a reason of
    /// this port's own.  Never accept on this, and never report it as
    /// upstream's error.
    Stuck(&'static str),
    /// `UnifyStuck errs`, **certified**: every state the search visited had
    /// exactly upstream's proposals, every proposal failed as upstream's
    /// would, so upstream's `unify s rightToLeftStrategy` is stuck on the
    /// same problem.  The caller may raise upstream's soft
    /// `SplitError.UnificationStuck`.  The string is the first recorded
    /// `UnificationFailure`, for messages.  The list is `errs` itself, for
    /// printing: kept only while error rendering records
    /// ([`crate::error_pretty::recording`]), and `None` then too if one of
    /// the failures has no record.
    UnificationStuck(&'static str, Option<Vec<std::rc::Rc<crate::error_pretty::UnifFailure>>>),
}

/// `unifyIndices gamma flex a us vs`.
///
/// `us` are the constructor's indices (`cixs`) and `vs` the target's (`ixs'`),
/// both living in `gamma` and both eliminating the index telescope of `a`.
///
/// See the module documentation for exactly which fragment is implemented.
/// **The caller must treat [`UnifyResult::Stuck`] as a refusal to split.**
///
/// `split_on_strict` is upstream's `eSplitOnStrict`: `true` exactly when the
/// caller split on a value of a strict (`SSet`) data type, which
/// `Rules/LHS.hs:1400` and `Coverage.hs:1034` turn into a local `--with-K`
/// for the unifier's `Deletion` step.  See [`KRule`].
///
/// `forced` is the `IsForced` list `allFlexVars forced gamma` reads, in
/// `gamma`'s order and padded with `NotForced`: both callers pass
/// `replicate (size delta1) NotForced ++ cforced` (`Rules/LHS.hs:1466`,
/// `Coverage.hs:1017`), the split constructor's forced arguments after the
/// unforced `Δ₁`.
pub fn unify_indices(
    tc: &mut Tc<'_>,
    gamma: &Telescope,
    a: Type,
    us: &[TermId],
    vs: &[TermId],
    split_on_strict: bool,
    forced: &[IsForced],
) -> TCM<UnifyResult> {
    let k_rule = KRule::of(tc.st.pragma_options(), split_on_strict);
    unify_indices_at(tc, k_rule, gamma, a, us, vs, forced, 0)
}

/// `FlexibleVar` (`Rules/LHS/Problem.hs:61`), minus `flexVar` (positional
/// here, see [`UState`]) and `flexKind` (always `ImplicitFlex`: `allFlexVars`
/// makes every variable one, `EtaExpandVar`'s `projFlexKind` keeps it, and
/// the dot/record kinds come only from interactive case splitting).
#[derive(Clone, Debug)]
pub(crate) struct FlexVar {
    /// `flexArgInfo`: hiding, origin and modality of the variable.
    info: ArgInfo,
    /// `flexForced`.
    forced: bool,
    /// `flexPos`: the variable's de Bruijn index in the *initial* telescope.
    pos: Option<u32>,
}

/// `allFlexVars forced tel`:
///
/// ```haskell
/// allFlexVars forced tel = zipWith3 makeFlex (downFrom n) (telToList tel) fs
///   where fs = forced ++ repeat NotForced
///         makeFlex i d f = FlexibleVar (getArgInfo d) f ImplicitFlex (Just i) i
/// ```
fn all_flex_vars(tc: &Tc<'_>, forced: &[IsForced], tel: &Telescope) -> Vec<Option<FlexVar>> {
    let n = tel.len();
    tel.entries
        .iter()
        .enumerate()
        .map(|(j, e)| {
            Some(FlexVar {
                info: tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone(),
                forced: matches!(forced.get(j), Some(IsForced::Forced)),
                pos: Some((n - 1 - j) as u32),
            })
        })
        .collect()
}

/// `FlexChoice` (`Rules/LHS/Problem.hs:92`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlexChoice {
    ChooseLeft,
    ChooseRight,
    ChooseEither,
}

/// `firstChoice`: the first choice that is not `ChooseEither`.
fn first_choice(cs: impl IntoIterator<Item = FlexChoice>) -> FlexChoice {
    cs.into_iter()
        .find(|c| *c != FlexChoice::ChooseEither)
        .unwrap_or(FlexChoice::ChooseEither)
}

/// `chooseFlex` on `Int` (and so on `flexPos` and `flexVar`): the *smaller*
/// is chosen.
fn choose_int(x: u32, y: u32) -> FlexChoice {
    match x.cmp(&y) {
        std::cmp::Ordering::Less => FlexChoice::ChooseLeft,
        std::cmp::Ordering::Equal => FlexChoice::ChooseEither,
        std::cmp::Ordering::Greater => FlexChoice::ChooseRight,
    }
}

/// `chooseFlex (FlexibleVar ai1 fc1 f1 p1 i1) (FlexibleVar ai2 fc2 f2 p2 i2)`
/// (`Rules/LHS/Problem.hs:166`):
///
/// ```haskell
/// firstChoice [ chooseFlex f1 f2, chooseFlex fc1 fc2, chooseFlex ai1 ai2
///             , chooseFlex p1 p2, chooseFlex i1 i2]
/// ```
///
/// `f` is the kind (always `ImplicitFlex`, so `ChooseEither`); `fc` the
/// forcedness (a forced variable is chosen); `ai` the `ArgInfo` (an
/// `Inserted` origin, then a hidden or instance variable, is chosen); then the
/// smaller original position, then the smaller current index.  A choice names
/// the variable that `Solution` *solves*.
fn choose_flex(fi: &FlexVar, i: u32, fj: &FlexVar, j: u32) -> FlexChoice {
    use agda_syntax::common::{Hiding, Origin};
    let forced = match (fi.forced, fj.forced) {
        (true, false) => FlexChoice::ChooseLeft,
        (false, true) => FlexChoice::ChooseRight,
        _ => FlexChoice::ChooseEither,
    };
    let origin = match (&fi.info.origin, &fj.info.origin) {
        (Origin::Inserted, Origin::Inserted) => FlexChoice::ChooseEither,
        (Origin::Inserted, _) => FlexChoice::ChooseLeft,
        (_, Origin::Inserted) => FlexChoice::ChooseRight,
        (Origin::Reflected, Origin::Reflected) => FlexChoice::ChooseEither,
        (Origin::Reflected, _) => FlexChoice::ChooseLeft,
        (_, Origin::Reflected) => FlexChoice::ChooseRight,
        _ => FlexChoice::ChooseEither,
    };
    let hiding = match (&fi.info.hiding, &fj.info.hiding) {
        (Hiding::Hidden, Hiding::Hidden) => FlexChoice::ChooseEither,
        (Hiding::Hidden, _) => FlexChoice::ChooseLeft,
        (_, Hiding::Hidden) => FlexChoice::ChooseRight,
        (Hiding::Instance(_), Hiding::Instance(_)) => FlexChoice::ChooseEither,
        (Hiding::Instance(_), _) => FlexChoice::ChooseLeft,
        (_, Hiding::Instance(_)) => FlexChoice::ChooseRight,
        _ => FlexChoice::ChooseEither,
    };
    // `instance ChooseFlex ArgInfo`: `firstChoice [origin, hiding]`.
    let arg_info = first_choice([origin, hiding]);
    let pos = match (fi.pos, fj.pos) {
        (None, None) => FlexChoice::ChooseEither,
        (None, Some(_)) => FlexChoice::ChooseLeft,
        (Some(_), None) => FlexChoice::ChooseRight,
        (Some(x), Some(y)) => choose_int(x, y),
    };
    first_choice([FlexChoice::ChooseEither, forced, arg_info, pos, choose_int(i, j)])
}

/// `permuteFlex` / `liftFlexibles`, done by reading each old variable's image
/// under the step's substitution `new ⊢ sigma : old`.
///
/// A variable that `sigma` sends to a variable keeps its `FlexibleVar`
/// (`solveVar`'s `permuteFlex (reverseP rho)`); a variable sent to anything
/// else — the solved one — drops out.  With `record_fields`, a variable sent
/// to a record constructor pattern of variables is `EtaExpandVar`'s: each
/// field variable gets the expanded variable's `ArgInfo`, forcedness and
/// position (`projectFlexible`).  A new variable no old one reaches stays
/// `None`, i.e. not flexible, as it would be absent from upstream's list.
fn propagate_flex(
    tc: &mut Tc<'_>,
    s: &UState,
    sigma: &PatSubst,
    new_len: usize,
    record_fields: bool,
) -> TCM<Vec<Option<FlexVar>>> {
    let m = s.var_count();
    let mut out: Vec<Option<FlexVar>> = vec![None; new_len];
    let put = |out: &mut Vec<Option<FlexVar>>, y: u32, f: FlexVar| {
        if let Some(j) = new_len.checked_sub(y as usize + 1) {
            out[j] = Some(f);
        }
    };
    for jo in 0..m {
        let Some(f) = s.flex.get(jo).cloned().flatten() else {
            continue;
        };
        let x = (m - 1 - jo) as u32;
        match lookup_pat(tc, sigma, x)? {
            Pattern::VarP(_, y) => put(&mut out, y.index, f),
            Pattern::ConP(_, ci, ps) if record_fields && ci.record => {
                for q in ps.iter() {
                    if let Pattern::VarP(_, y) = &q.thing.thing {
                        put(&mut out, y.index, f.clone());
                    }
                }
            }
            _ => {}
        }
    }
    Ok(out)
}

/// How deep the higher-dimensional unification of `Injectivity` may nest.
///
/// Upstream recurses with no bound: "this doesn't get stuck in a loop because
/// a type should never be indexed over itself" (`Unify.hs:578`).  The depth is
/// the height of the tower "`D` is indexed over `E`, which is indexed over …",
/// which is fixed by the program's `data` declarations, but the port forbids
/// unbounded recursion on user-sized data, so past this depth the step is
/// `Stuck` — a refusal, never a wrong answer.
const HDU_DEPTH_LIMIT: u32 = 32;

/// `unifyIndices'` (`Unify.hs:196`), with the hdu nesting depth threaded
/// through.
fn unify_indices_at(
    tc: &mut Tc<'_>,
    k_rule: KRule,
    gamma: &Telescope,
    a: Type,
    us: &[TermId],
    vs: &[TermId],
    forced: &[IsForced],
    depth: u32,
) -> TCM<UnifyResult> {
    if us.len() != vs.len() {
        return crate::monad::base::impossible();
    }
    if us.is_empty() {
        // `([], []) -> pure $ Unifies (tel, idS, [], …)`.
        return Ok(UnifyResult::Unifies {
            tel: gamma.clone(),
            sigma: PatSubst::Id,
            log: None,
        });
    }
    let Some(st) = init_unify_state(tc, gamma, a, us, vs, forced)? else {
        return Ok(UnifyResult::Stuck(
            "index unification: the index telescope is shorter than the indices",
        ));
    };
    unify(tc, k_rule, st, depth)
}

/// `UnifyState` (`Unify/Types.hs:70`).
///
/// ```haskell
/// data UnifyState = UState
///   { varTel   :: Telescope     -- ^ Don't reduce!
///   , flexVars :: FlexibleVars
///   , eqTel    :: Telescope     -- ^ Can be reduced eagerly.
///   , eqLHS    :: [Arg Term]    -- ^ Ends up in dot patterns (should not be reduced eagerly).
///   , eqRHS    :: [Arg Term]    -- ^ Ends up in dot patterns (should not be reduced eagerly).
///   }
/// ```
///
/// `eqTel` lives in `varTel`, and entry `k` of it in `varTel` extended by the
/// entries before it: an equation's *type* may mention earlier equation
/// variables, which is what upstream's `isHom` guard is about.  `eqLHS` and
/// `eqRHS` live in `varTel` alone.
///
/// # Deviation from the Haskell original
///
/// `flexVars` is kept *positionally*: entry `j` of [`UState::flex`] is the
/// `FlexibleVar` of `varTel`'s entry `j` (de Bruijn index `n-1-j`), `None`
/// when that variable is not flexible.  Upstream keys the list on the
/// variable (`flexVar`) and rewrites the keys with `permuteFlex` /
/// `liftFlexibles` as the telescope changes; here the same bookkeeping is
/// done by reading each old variable's image through the step's pattern
/// substitution ([`propagate_flex`]).  All call sites pass `allFlexVars`
/// ("All variables are flexible"), so every variable starts flexible, with
/// kind `ImplicitFlex` and position `Just i`.
#[derive(Clone)]
pub(crate) struct UState {
    /// `varTel`.
    pub(crate) var_tel: Telescope,
    /// `flexVars`, aligned with `var_tel`'s entries.
    pub(crate) flex: Vec<Option<FlexVar>>,
    /// `eqTel`.
    pub(crate) eq_tel: Telescope,
    /// `map unArg eqLHS`.
    pub(crate) eq_lhs: Vec<TermId>,
    /// `map unArg eqRHS`.
    pub(crate) eq_rhs: Vec<TermId>,
}

impl UState {
    /// `varCount`.
    fn var_count(&self) -> usize {
        self.var_tel.len()
    }
    /// `eqCount`.
    fn eq_count(&self) -> usize {
        self.eq_tel.len()
    }
    /// `findFlexible i flexVars`.
    fn flex_of(&self, i: u32) -> Option<&FlexVar> {
        let n = self.var_count();
        let j = n.checked_sub(i as usize + 1)?;
        self.flex.get(j).and_then(Option::as_ref)
    }
    /// `isJust (findFlexible i flexVars)`.
    fn is_flexible(&self, i: u32) -> bool {
        self.flex_of(i).is_some()
    }
    /// `varTel `abstract` telFromList (take k (telToList eqTel))`: the context
    /// entry `k` of `eqTel` is stated in.
    fn var_eq_ctx(&self, k: usize) -> Telescope {
        let mut t = self.var_tel.clone();
        t.entries.extend(self.eq_tel.entries[..k].iter().copied());
        t
    }
}

/// `initUnifyState` (`Unify/Types.hs:161`).
///
/// ```haskell
/// initUnifyState tel flex a lhs rhs = do
///   (tel, a, lhs, rhs) <- instantiateFull (tel, a, lhs, rhs)
///   let n = size lhs
///   unless (n == size rhs) __IMPOSSIBLE__
///   TelV eqTel _ <- telView a
///   unless (n == size eqTel) __IMPOSSIBLE__
///   return $ UState tel flex eqTel lhs rhs
/// ```
///
/// `None` is the second `__IMPOSSIBLE__`, answered with a refusal.
fn init_unify_state(
    tc: &mut Tc<'_>,
    gamma: &Telescope,
    a: Type,
    us: &[TermId],
    vs: &[TermId],
    forced: &[IsForced],
) -> TCM<Option<UState>> {
    let var_tel = crate::generalize::instantiate_full_tele(tc, gamma)?;
    let flex = all_flex_vars(tc, forced, &var_tel);
    let n = us.len();
    let (eq_tel, lhs, rhs) = tc.add_context_tele(&var_tel.clone(), |tc| {
        let a = crate::generalize::instantiate_full_ty(tc, a)?;
        let mut lhs = Vec::with_capacity(n);
        for &u in us {
            lhs.push(crate::generalize::instantiate_full(tc, u)?);
        }
        let mut rhs = Vec::with_capacity(n);
        for &v in vs {
            rhs.push(crate::generalize::instantiate_full(tc, v)?);
        }
        // `telView a`, reducing; upstream takes every `Pi` and then checks the
        // count, which for `defType d `piApply` pars` is the index count.
        let (eq_tel, _) = crate::telescope::tele_view_up_to_m(tc, n, a)?;
        Ok::<_, crate::monad::base::TCErr>((eq_tel, lhs, rhs))
    })?;
    if eq_tel.len() != n {
        return Ok(None);
    }
    Ok(Some(UState {
        var_tel,
        flex,
        eq_tel,
        eq_lhs: lhs,
        eq_rhs: rhs,
    }))
}

/// `getEquality k s`'s type: entry `k` of `flattenTel eqTel`, i.e. stated in
/// all of `varTel ++ eqTel`.
fn get_equality_dom(tc: &mut Tc<'_>, s: &UState, k: usize) -> crate::syntax_internal::DomId {
    let n = s.eq_count();
    let dom = s.eq_tel.entries[k].dom;
    // `flattenTel` raises entry `k` by `n - k`.
    let rho = raise_s(&mut tc.st.terms, (n - k) as u32);
    apply_subst_dom(&mut tc.st.terms, Tier::Scratch, rho, dom)
}

/// `isHom n x` (`Unify.hs:267`): `x` lowered by `n` if the variables
/// `0..n-1` do not occur in it.
///
/// "This is naturally sensitive to normalization."  Applied to an equation's
/// type in `varTel ++ eqTel` with `n = eqCount`, it asks that the type not
/// mention any equation variable — i.e. that the equation be homogeneous.
fn is_hom(tc: &mut Tc<'_>, n: usize, a: Type) -> Option<Type> {
    let n = n as u32;
    if !crate::free::all_free_var(&mut tc.st.terms, |x| x >= n, &a) {
        return None;
    }
    if n == 0 {
        return Some(a);
    }
    let rho = strengthen_s(&mut tc.st.terms, n, id_s());
    Some(apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, a))
}

/// `reduce` (or `normalise`) on a telescope stated in `outer`: each entry's
/// type, in `outer` extended by the entries before it.
///
/// This is upstream's `lensEqTel reduce` after a step (`Unify.hs:547`, `:653`)
/// and `lensVarTel normalise` before `solutionStep` retries (`Unify.hs:878`).
fn map_tele_types(
    tc: &mut Tc<'_>,
    outer: &Telescope,
    tel: &Telescope,
    normalise: bool,
) -> TCM<Telescope> {
    let mut out = crate::syntax_internal::Tele::empty();
    let mut ctx = outer.clone();
    for e in &tel.entries {
        let d = *tc.st.terms.dom(e.dom);
        let v = tc.add_context_tele(&ctx, |tc| {
            if normalise {
                crate::reduce::normalise(tc, d.value)
            } else {
                crate::reduce::reduce(tc, d.value)
            }
        })?;
        let nd = if v == d.value {
            e.dom
        } else {
            let mut d2 = d;
            d2.value = v;
            tc.st.terms.alloc_dom(Tier::Scratch, d2)
        };
        out.extend(e.name, nd);
        ctx.extend(e.name, nd);
    }
    Ok(out)
}

/// `solveEq k u s` (`Unify/Types.hs:270`): solve equation `k` with `u`, which
/// lives in `varTel`.
///
/// ```haskell
/// solveEq k u s = (,sigma) $ s
///     { eqTel    = applyUnder k (eqTel s) u'
///     , eqLHS    = dropAt k $ eqLHS s
///     , eqRHS    = dropAt k $ eqRHS s
///     }
///   where
///     u'    = raise k u
/// ```
///
/// `sigma` is the unification *proof*, which only `buildLeftInverse` reads;
/// see the module header.
/// `solveEq`'s second component (`Unify/Types.hs:259`), the step's
/// `unifyProof`:
///
/// ```haskell
/// sigma = liftS (n-k-1) $ consS (dotP u') idS   where u' = raise k u; n = eqCount s
/// ```
fn solve_eq_proof(tc: &mut Tc<'_>, n: usize, k: usize, u: TermId) -> PatSubst {
    let u1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, k as u32, u);
    PatSubst::lift(
        (n - k - 1) as u32,
        PatSubst::cons(Pattern::DotP(PatternInfoId(0), u1), PatSubst::Id),
    )
}

fn solve_eq(tc: &mut Tc<'_>, k: usize, u: TermId, s: UState) -> UState {
    let UState {
        var_tel,
        flex,
        eq_tel,
        mut eq_lhs,
        mut eq_rhs,
    } = s;
    // `applyUnder k tel u'`: the entries after `k` live under entry `k`, which
    // is their variable 0; substitute `raise k u` for it.
    let u1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, k as u32, u);
    let rho = cons_s(&mut tc.st.terms, u1, id_s());
    let tail = crate::syntax_internal::Tele {
        entries: eq_tel.entries[k + 1..].to_vec(),
    };
    let tail = crate::substitute::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho, &tail);
    let mut entries = eq_tel.entries[..k].to_vec();
    entries.extend(tail.entries);
    eq_lhs.remove(k);
    eq_rhs.remove(k);
    UState {
        var_tel,
        flex,
        eq_tel: crate::syntax_internal::Tele { entries },
        eq_lhs,
        eq_rhs,
    }
}

/// `consOfHIT` (`Datatypes.hs:71`) as the unifier asks it: is this a
/// constructor of a higher inductive type?  `Conflict`, `Cycle` and
/// `Injectivity` are all `UnifyStuck []` there, because two point
/// constructors of a HIT may be connected by a path.
///
/// The HIT test itself is [`crate::rules::data::cons_of_hit`], the one port
/// of `consOfHIT` (it reads `dataPathCons`).  What this wrapper adds is a
/// refusal when the constructor or its data type is not *visible* here —
/// missing from the signature, or abstract from outside its block — where
/// that function answers `false` as upstream's `return False` arms do.  For
/// the unifier `true` is the safe answer: it only makes the three steps
/// refuse.
fn cons_of_hit(tc: &Tc<'_>, c: crate::syntax_internal::ConHeadId) -> bool {
    let name = tc.st.terms.con_head(c).name;
    let visible = |q| {
        tc.st
            .def_id(q)
            .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
            .map(|d| d.the_def.clone())
    };
    let Some(Defn::Constructor(cd)) = visible(name) else {
        return true;
    };
    match visible(cd.data_name) {
        Some(Defn::Datatype(_)) => crate::rules::data::cons_of_hit(tc, name),
        Some(Defn::Record(_)) => false,
        _ => true,
    }
}

/* -------------------------------------------------------------------------- */
/* Strategies                                                                 */
/* -------------------------------------------------------------------------- */

/// `UnifyStep` (`Unify/Types.hs:300`), restricted to the steps this port
/// proposes.
enum UnifyStep {
    Deletion {
        k: usize,
        a: Type,
        u: TermId,
        v: TermId,
    },
    Solution {
        k: usize,
        /// `unDom solutionType`, already `isHom`-lowered into `varTel`.
        a: Type,
        /// `domInfo solutionType`.
        info: ArgInfo,
        /// `flexVar solutionVar`.
        i: u32,
        u: TermId,
        /// `solutionSide`: `Left ()` (`true`) when the variable is the
        /// equation's left-hand side, `Right ()` when its right.
        left: bool,
    },
    Injectivity {
        k: usize,
        d: crate::syntax_internal::QNameId,
        pars: Vec<TermId>,
        ixs: Vec<TermId>,
        c: crate::syntax_internal::ConHeadId,
    },
    Conflict {
        /// `conflictLeft`, a constructor application.
        u: TermId,
    },
    Cycle {
        /// `cycleOccursIn`.
        u: TermId,
    },
    EtaExpandVar {
        i: u32,
        d: crate::syntax_internal::QNameId,
        pars: Vec<TermId>,
    },
    EtaExpandEquation {
        k: usize,
        d: crate::syntax_internal::QNameId,
        pars: Vec<TermId>,
    },
    LitConflict,
    SkipIrrelevantEquation {
        k: usize,
    },
    /// `StripSizeSuc k u v`: equation `k` is `↑ u = ↑ v` (or one side `∞`)
    /// at a size type.
    StripSizeSuc {
        k: usize,
        u: TermId,
        v: TermId,
    },
    /// `TypeConInjectivity k d us vs`: equation `k` is `d us = d vs` at an
    /// `INJECTIVE` head `d`.
    TypeConInjectivity {
        k: usize,
        d: crate::syntax_internal::QNameId,
        us: Vec<TermId>,
        vs: Vec<TermId>,
    },
}

impl UnifyStep {
    /// The constructor's name, for `RAGDA_UNIFY_DEBUG`.
    fn name(&self) -> &'static str {
        match self {
            UnifyStep::Deletion { .. } => "Deletion",
            UnifyStep::Solution { .. } => "Solution",
            UnifyStep::Injectivity { .. } => "Injectivity",
            UnifyStep::Conflict { .. } => "Conflict",
            UnifyStep::Cycle { .. } => "Cycle",
            UnifyStep::EtaExpandVar { .. } => "EtaExpandVar",
            UnifyStep::EtaExpandEquation { .. } => "EtaExpandEquation",
            UnifyStep::LitConflict => "LitConflict",
            UnifyStep::SkipIrrelevantEquation { .. } => "SkipIrrelevantEquation",
            UnifyStep::StripSizeSuc { .. } => "StripSizeSuc",
            UnifyStep::TypeConInjectivity { .. } => "TypeConInjectivity",
        }
    }
}

/// The strategies `completeStrategyAt` (`Unify.hs:249`) tries, in its order.
///
/// All ten of upstream's are here, in its order (`Unify.hs:278-292`).
///
/// `injectivePragmaStrategy` ([`injective_pragma_strategy`]) and
/// `simplifySizesStrategy` ([`simplify_sizes_strategy`]) are in upstream's
/// places.
#[derive(Clone, Copy, Debug)]
enum Strategy {
    SkipIrrelevant,
    Basic,
    Literal,
    Data,
    EtaExpandVar,
    EtaExpandEquation,
    InjectiveTypeCon,
    InjectivePragma,
    SimplifySizes,
    CheckEquality,
}

const COMPLETE_STRATEGY: [Strategy; 10] = [
    Strategy::SkipIrrelevant,
    Strategy::Basic,
    Strategy::Literal,
    Strategy::Data,
    Strategy::EtaExpandVar,
    Strategy::EtaExpandEquation,
    Strategy::InjectiveTypeCon,
    Strategy::InjectivePragma,
    Strategy::SimplifySizes,
    Strategy::CheckEquality,
];

/// `simplifySizesStrategy k s` (`Unify.hs:461`).
///
/// ```haskell
/// isSizeName <- isSizeNameTest
/// Equal (unDom -> a) u v <- getReducedEquality k s
/// case unEl a of
///   Def d _ -> do
///     guard $ isSizeName d
///     su <- sizeView u; sv <- sizeView v
///     case (su, sv) of
///       (SizeSuc u, SizeSuc v) -> return $ StripSizeSuc k u v
///       (SizeSuc u, SizeInf  ) -> return $ StripSizeSuc k u v
///       (SizeInf  , SizeSuc v) -> return $ StripSizeSuc k u v
///       _ -> mzero
///   _ -> mzero
/// ```
///
/// In the `SizeInf` arms upstream's `u`/`v` are the *unstripped* other
/// side's binding from the pattern (`∞` itself), as here.
fn simplify_sizes_strategy(tc: &mut Tc<'_>, s: &UState, k: usize) -> TCM<Vec<UnifyStep>> {
    if !crate::sized_types::sized_types_option(tc) {
        return Ok(Vec::new());
    }
    let dom = get_equality_dom(tc, s, k);
    let a = crate::rules::term::dom_type(tc, dom);
    let var_tel = s.var_tel.clone();
    let (a, u, v) = tc.add_context_tele(&var_tel, |tc| {
        Ok::<_, crate::monad::base::TCErr>((
            crate::reduce::reduce(tc, a.term)?,
            crate::reduce::reduce(tc, s.eq_lhs[k])?,
            crate::reduce::reduce(tc, s.eq_rhs[k])?,
        ))
    })?;
    let a = tc.st.terms.force(a);
    let Term::Def(d, _) = tc.st.terms.view(a) else {
        return Ok(Vec::new());
    };
    if !crate::sized_types::is_size_name(tc, d) {
        return Ok(Vec::new());
    }
    use crate::sized_types::SizeView as SV;
    let su = crate::sized_types::size_view(tc, u)?;
    let sv = crate::sized_types::size_view(tc, v)?;
    Ok(match (su, sv) {
        (SV::SizeSuc(u2), SV::SizeSuc(v2)) => vec![UnifyStep::StripSizeSuc { k, u: u2, v: v2 }],
        (SV::SizeSuc(u2), SV::SizeInf) => vec![UnifyStep::StripSizeSuc { k, u: u2, v }],
        (SV::SizeInf, SV::SizeSuc(v2)) => vec![UnifyStep::StripSizeSuc { k, u, v: v2 }],
        _ => Vec::new(),
    })
}

/// `injectivePragmaStrategy k s` (`Unify.hs:505-516`).
///
/// ```haskell
/// eq <- eqUnLevel =<< getReducedEquality k s
/// case eq of
///   Equal a u@(Def d es) v@(Def d' es') | d == d' -> do
///     def <- getConstInfo d
///     guard $ defInjective def
///     let us = mustAllApplyElims es
///         vs = mustAllApplyElims es'
///     return $ TypeConInjectivity k d us vs
///   _ -> mzero
/// ```
///
/// `injectiveTypeConStrategy`, its neighbour, is `--injective-type-constructors`,
/// which the front end refuses.  A spine that is not all `Apply` is
/// `mustAllApplyElims`'s `__IMPOSSIBLE__` upstream; here it proposes nothing,
/// which can only refuse more.
fn injective_pragma_strategy(tc: &mut Tc<'_>, s: &UState, k: usize) -> TCM<Vec<UnifyStep>> {
    injectivity_strategy(tc, s, k, |def| Ok(def.injective))
}

/// `injectiveTypeConStrategy k s` (`Unify.hs:478-503`).
///
/// ```haskell
/// injTyCon <- optInjectiveTypeConstructors <$> pragmaOptions
/// guard injTyCon
/// eq <- eqUnLevel =<< getReducedEquality k s
/// case eq of
///   Equal a u@(Def d es) v@(Def d' es') | d == d' -> do
///     def <- getConstInfo d
///     guard $ case theDef def of
///       Datatype{} -> True;  Record{} -> True;  Axiom{} -> True
///       DataOrRecSig{} -> True
///       AbstractDefn{} -> False -- True triggers issue #2250
///       Function{} -> False;  Primitive{} -> False
///       PrimitiveSort{} -> __IMPOSSIBLE__ ; GeneralizableVar{} -> __IMPOSSIBLE__
///       Constructor{} -> __IMPOSSIBLE__
///     …
///     return $ TypeConInjectivity k d us vs
///   _ -> mzero
/// ```
///
/// `getConstInfo` is abstract-aware ([`crate::opacity::visible_def`]), which
/// is what makes an abstract type seen from outside an `AbstractDefn`.  The
/// `__IMPOSSIBLE__` arms are refusals.  The rest of the strategy is
/// [`injective_pragma_strategy`]'s, as upstream.
fn injective_type_con_strategy(tc: &mut Tc<'_>, s: &UState, k: usize) -> TCM<Vec<UnifyStep>> {
    if !tc.st.pragma_options().injective_type_constructors {
        return Ok(Vec::new());
    }
    injectivity_strategy(tc, s, k, |def| match &def.the_def {
        Defn::Datatype(_) | Defn::Record(_) | Defn::Axiom { .. } | Defn::DataOrRecSig { .. } => Ok(true),
        Defn::AbstractDefn(_) | Defn::Function(_) | Defn::Primitive(_) => Ok(false),
        Defn::GeneralizableVar { .. } | Defn::Constructor(_) => Err(crate::monad::base::TCErr::NotImplemented(
            "injectiveTypeConStrategy at a generalizable variable or a constructor \
             (upstream's __IMPOSSIBLE__, Unify.hs:495-497)",
        )),
    })
}

/// The shared body of [`injective_pragma_strategy`] and
/// [`injective_type_con_strategy`]: `d us = d vs` at a head `guard` admits.
fn injectivity_strategy(
    tc: &mut Tc<'_>,
    s: &UState,
    k: usize,
    guard: impl FnOnce(&crate::monad::state::Definition) -> TCM<bool>,
) -> TCM<Vec<UnifyStep>> {
    let var_tel = s.var_tel.clone();
    let (u, v) = tc.add_context_tele(&var_tel, |tc| {
        Ok::<_, crate::monad::base::TCErr>((
            crate::reduce::reduce(tc, s.eq_lhs[k])?,
            crate::reduce::reduce(tc, s.eq_rhs[k])?,
        ))
    })?;
    let (u, v) = (un_level(tc, u), un_level(tc, v));
    let (Term::Def(d, _), Term::Def(d2, _)) = (tc.st.terms.view(u), tc.st.terms.view(v)) else {
        return Ok(Vec::new());
    };
    if d != d2 {
        return Ok(Vec::new());
    }
    let Some(def) = tc
        .st
        .def_id(d)
        .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
    else {
        return Ok(Vec::new());
    };
    if !guard(&def)? {
        return Ok(Vec::new());
    }
    let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
    let es2: Vec<Elim> = tc.st.terms.spine(v).to_vec();
    let (Some(us), Some(vs)) = (
        crate::conversion::all_apply_elims(&es),
        crate::conversion::all_apply_elims(&es2),
    ) else {
        return Ok(Vec::new());
    };
    Ok(vec![UnifyStep::TypeConInjectivity {
        k,
        d,
        us: us.into_iter().map(|(_, t)| t).collect(),
        vs: vs.into_iter().map(|(_, t)| t).collect(),
    }])
}

/// `unifyStep s (TypeConInjectivity k d us vs)` (`Unify.hs:778-789`).
///
/// ```haskell
/// dtype <- defType <$> getConstInfo d
/// TelV dtel _ <- telView dtype
/// let deq = Def d $ map' Apply $ teleArgs dtel
/// Unifies <$> do
///  lensEqTel reduce $ s
///   { eqTel = dtel `abstract` applyUnder k (eqTel s) (raise k deq)
///   , eqLHS = us ++! dropAt k (eqLHS s)
///   , eqRHS = vs ++! dropAt k (eqRHS s)
///   }
/// ```
///
/// `dtel` goes in front of the whole equation telescope and nothing after it
/// is raised past it, so the result is well scoped only when no equation
/// type mentions a variable of `varTel` (and `dtel`, `us`, `vs` have one
/// length).  The step is taken only then; otherwise it is refused, which
/// can only reject more.
fn type_con_injectivity_step(
    tc: &mut Tc<'_>,
    s: &UState,
    k: usize,
    d: crate::syntax_internal::QNameId,
    us: &[TermId],
    vs: &[TermId],
) -> TCM<StepOut> {
    let Some(dtype) = tc
        .st
        .def_id(d)
        .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
        .map(|x| x.ty.get())
    else {
        return crate::monad::base::impossible();
    };
    let (dtel, _) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, dtype)?;
    let m = dtel.len();
    if us.len() != m || vs.len() != m {
        return Ok(StepOut::Stuck(StuckWhy::Port(
            "index unification: TypeConInjectivity at a head not applied to its whole telescope",
        )));
    }
    // Entry `j` of `eqTel` lives in `varTel` extended by the `j` entries
    // before it: it must mention only those.
    for (j, e) in s.eq_tel.entries.iter().enumerate() {
        let t = *tc.st.terms.dom(e.dom);
        let j = j as u32;
        if !crate::free::all_free_var(&mut tc.st.terms, |x| x < j, &t.value) {
            return Ok(StepOut::Stuck(StuckWhy::Port(
                "index unification: TypeConInjectivity with an equation type over the pattern variables",
            )));
        }
    }
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &dtel);
    let deq = tc.st.terms.def(Tier::Scratch, d, &args);
    // `applyUnder k (eqTel s) (raise k deq)`, as `solve_eq` does it.
    let u1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, k as u32, deq);
    let rho = cons_s(&mut tc.st.terms, u1, id_s());
    let tail = crate::syntax_internal::Tele {
        entries: s.eq_tel.entries[k + 1..].to_vec(),
    };
    let tail = crate::substitute::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho, &tail);
    // `dtel `abstract` …`.
    let mut entries = dtel.entries.clone();
    entries.extend(s.eq_tel.entries[..k].iter().cloned());
    entries.extend(tail.entries);
    let eq_tel = crate::syntax_internal::Tele { entries };
    let eq_tel = map_tele_types(tc, &s.var_tel, &eq_tel, false)?;
    let side = |new: &[TermId], old: &[TermId]| {
        let mut out = new.to_vec();
        out.extend(old[..k].iter().copied());
        out.extend(old[k + 1..].iter().copied());
        out
    };
    Ok(StepOut::Unifies(
        UState {
            var_tel: s.var_tel.clone(),
            flex: s.flex.clone(),
            eq_tel,
            eq_lhs: side(us, &s.eq_lhs),
            eq_rhs: side(vs, &s.eq_rhs),
        },
        None,
        None,
    ))
}

/// `unifyStep s (StripSizeSuc k u v)` (`Unify.hs:756-769`): equation `k`
/// becomes `u = v : Size`, and the later equation types see `↑ x` for its
/// variable.  "TODO: tellUnifyProof sub but sizeSu is not a constructor, so
/// sub is not a PatternSubstitution!": no proof term is logged.
fn strip_size_suc_step(tc: &mut Tc<'_>, s: &UState, k: usize, u: TermId, v: TermId) -> TCM<StepOut> {
    let size_ty = crate::sized_types::size_type(tc)?;
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let size_su = crate::sized_types::size_suc(tc, 1, v0)?;
    let n = s.eq_count();
    // `sub = liftS (n-k-1) $ consS sizeSu $ raiseS 1`.
    let r1 = raise_s(&mut tc.st.terms, 1);
    let c = crate::substitute::cons_s(&mut tc.st.terms, size_su, r1);
    let sub = crate::substitute::lift_s(&mut tc.st.terms, (n - k - 1) as u32, c);
    let mut flat = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, &s.eq_tel);
    // `updateAt k (fmap $ const sizeTy)`.
    let mut dd = *tc.st.terms.dom(flat[k]);
    dd.value = size_ty.term;
    dd.sort = Some(size_ty.sort);
    flat[k] = tc.st.terms.alloc_dom(Tier::Scratch, dd);
    let flat: Vec<crate::syntax_internal::DomId> = flat
        .into_iter()
        .map(|d| apply_subst_dom(&mut tc.st.terms, Tier::Scratch, sub, d))
        .collect();
    let names: Vec<agda_utils::Symbol> = s.eq_tel.entries.iter().map(|e| e.name).collect();
    let eq_tel = crate::telescope::unflatten_tel(&mut tc.st.terms, Tier::Scratch, &names, &flat);
    let mut eq_lhs = s.eq_lhs.clone();
    let mut eq_rhs = s.eq_rhs.clone();
    eq_lhs[k] = u;
    eq_rhs[k] = v;
    Ok(StepOut::Unifies(
        UState { var_tel: s.var_tel.clone(), flex: s.flex.clone(), eq_tel, eq_lhs, eq_rhs },
        None,
        None,
    ))
}

/// `strat k s`: the steps one strategy proposes at equation `k`, in order.
fn propose(tc: &mut Tc<'_>, s: &UState, k: usize, strat: Strategy) -> TCM<Vec<UnifyStep>> {
    // `RAGDA_UNIFY_DEBUG`: the step-outcome lines are printed only once a
    // step returns, so a strategy that never returns would be invisible.
    if std::env::var_os("RAGDA_UNIFY_DEBUG").is_some() {
        eprintln!("UNIFYDEBUG propose eqs={} k={k} {strat:?}", s.eq_count());
    }
    match strat {
        Strategy::SkipIrrelevant => skip_irrelevant_strategy(tc, s, k),
        Strategy::Basic => basic_unify_strategy(tc, s, k),
        Strategy::Literal => literal_strategy(tc, s, k),
        Strategy::Data => data_strategy(tc, s, k),
        Strategy::EtaExpandVar => eta_expand_var_strategy(tc, s, k),
        Strategy::EtaExpandEquation => eta_expand_equation_strategy(tc, s, k),
        Strategy::InjectiveTypeCon => injective_type_con_strategy(tc, s, k),
        Strategy::InjectivePragma => injective_pragma_strategy(tc, s, k),
        Strategy::SimplifySizes => simplify_sizes_strategy(tc, s, k),
        Strategy::CheckEquality => check_equality_strategy(tc, s, k),
    }
}

/// `etaExpandEquationStrategy` (`Unify.hs:433`).
///
/// ```haskell
/// Equal (unDom -> a) u v <- getReducedEqualityUnraised k s
/// (d, pars) <- catMaybesMP $ addContext tel $ isEtaRecordType a
/// guard =<< orM
///   [ (Right True ==) <$> runBlocked (isSingletonRecord d pars)
///   , shouldProject u
///   , shouldProject v
///   ]
/// return $ EtaExpandEquation k d pars
/// ```
///
/// `shouldProject` is `True` for a record constructor, `usesCopatterns f`
/// for a `Def f`, and `rewUsesCopatterns` for a variable, which is `False`
/// without `--local-rewriting` (outside ragda's scope).  Here `usesCopatterns`
/// is taken to be `False` and `isSingletonRecord` to be "has no fields", so
/// the step is proposed in a subset of upstream's cases.
fn eta_expand_equation_strategy(
    tc: &mut Tc<'_>,
    s: &UState,
    k: usize,
) -> TCM<Vec<UnifyStep>> {
    let ctx = s.var_eq_ctx(k);
    let a0 = crate::rules::term::dom_type(tc, s.eq_tel.entries[k].dom);
    let a = tc.add_context_tele(&ctx, |tc| crate::reduce::reduce(tc, a0.term))?;
    let Term::Def(d, _) = tc.st.terms.view(a) else {
        return Ok(Vec::new());
    };
    if !crate::conversion::is_eta_record(tc, d) {
        return Ok(Vec::new());
    }
    let es: Vec<Elim> = tc.st.terms.spine(a).to_vec();
    let Some(args) = crate::conversion::all_apply_elims(&es) else {
        return Ok(Vec::new());
    };
    let pars: Vec<TermId> = args.iter().map(|(_, t)| *t).collect();
    let (u, v) = (s.eq_lhs[k], s.eq_rhs[k]);
    let (u, v) = tc.add_context_tele(&s.var_tel.clone(), |tc| {
        Ok::<_, crate::monad::base::TCErr>((
            crate::reduce::reduce(tc, u)?,
            crate::reduce::reduce(tc, v)?,
        ))
    })?;
    let should_project = |tc: &Tc<'_>, t: TermId| match tc.st.terms.term(t) {
        Term::Con(c, _, _) => is_record_constructor(tc, c),
        _ => false,
    };
    if is_fieldless_record(tc, d) || should_project(tc, u) || should_project(tc, v) {
        return Ok(vec![UnifyStep::EtaExpandEquation { k, d, pars }]);
    }
    Ok(Vec::new())
}

/// `unifyStep s EtaExpandEquation{…}` (`Unify.hs:712-735`).
///
/// ```haskell
/// let delta = _recTel recd `apply` pars
///     c     = _recConHead recd
/// lhs   <- expandKth $ eqLHS s
/// rhs   <- expandKth $ eqRHS s
/// let (tel, sigma) = expandTelescopeVar (eqTel s) k delta c
/// tellUnifyProof sigma
/// Unifies <$> lensEqTel reduce s { eqTel = tel, eqLHS = lhs, eqRHS = rhs }
///   where
///     expandKth us = do
///       let (us1,v:us2) = splitExactlyAt k us
///       mvs <- etaExpandRecord d pars (unArg v)
///       case mvs of
///         Nothing -> lift $ patternViolation neverUnblock -- Issue #8636
///         Just (_, vs) -> do
///           vs <- addContext (varTel s) $ reduce vs
///           return $ us1 ++ vs ++ us2
/// ```
///
/// Issue #8636's `patternViolation neverUnblock` (a constructor of a
/// *different* record type) is a refusal here.
fn eta_expand_equation_step(
    tc: &mut Tc<'_>,
    s: &UState,
    k: usize,
    d: crate::syntax_internal::QNameId,
    pars: &[TermId],
) -> TCM<StepOut> {
    let Some(Defn::Record(rd)) = tc.st.def_id(d).and_then(|x| crate::opacity::visible_def(tc.st, &tc.env, x)).map(|x| x.the_def.clone())
    else {
        return crate::monad::base::impossible();
    };
    let (rtel, c) = (rd.tel.clone(), rd.con_head);
    if pars.len() > rtel.len() {
        return Ok(StepOut::Stuck(StuckWhy::Port("index unification: a record applied to too many parameters")));
    }
    let delta = crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &rtel, pars);
    let par_elims: Vec<Elim> = {
        let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
        pars.iter().map(|p| Elim::Apply(info, *p)).collect()
    };
    let var_tel = s.var_tel.clone();
    let mut sides: [Vec<TermId>; 2] = [Vec::new(), Vec::new()];
    for (side, old) in [&s.eq_lhs, &s.eq_rhs].into_iter().enumerate() {
        let v = old[k];
        let vs = tc.add_context_tele(&var_tel, |tc| {
            let w = crate::reduce::reduce(tc, v)?;
            let Some((_, args)) = crate::conversion::atom::eta_expand_record(tc, d, &par_elims, w)?
            else {
                return Ok::<_, crate::monad::base::TCErr>(None);
            };
            let mut out = Vec::with_capacity(args.len());
            for (_, a) in args {
                out.push(crate::reduce::reduce(tc, a)?);
            }
            Ok(Some(out))
        })?;
        let Some(vs) = vs else {
            return Ok(StepOut::Stuck(StuckWhy::Port(
                "index unification: EtaExpandEquation met a constructor of another record type",
            )));
        };
        if vs.len() != delta.len() {
            return Ok(StepOut::Stuck(StuckWhy::Port(
                "index unification: EtaExpandEquation's fields do not match the record telescope",
            )));
        }
        let mut new = old[..k].to_vec();
        new.extend(vs);
        new.extend(old[k + 1..].iter().copied());
        sides[side] = new;
    }
    let (eq_tel, _proof) = expand_telescope_var(tc, &s.eq_tel, k, &delta, c)?;
    let eq_tel = map_tele_types(tc, &var_tel, &eq_tel, false)?;
    let [eq_lhs, eq_rhs] = sides;
    Ok(StepOut::Unifies(
        UState {
            var_tel,
            flex: s.flex.clone(),
            eq_tel,
            eq_lhs,
            eq_rhs,
        },
        None,
        None,
    ))
}

/// `skipIrrelevantStrategy` (`Unify.hs:513`).
///
/// ```haskell
/// let Equal a _ _ = getEquality k s
/// addContext (varTel s `abstract` eqTel s) $
///   guard . (== Right True) =<< runBlocked (isIrrelevantOrPropM a)
/// return $ SkipIrrelevantEquation k
/// ```
fn skip_irrelevant_strategy(tc: &mut Tc<'_>, s: &UState, k: usize) -> TCM<Vec<UnifyStep>> {
    let dom = get_equality_dom(tc, s, k);
    let info = tc.st.terms.arg_info(tc.st.terms.dom(dom).info).clone();
    if agda_syntax::common::is_irrelevant(&info) {
        return Ok(vec![UnifyStep::SkipIrrelevantEquation { k }]);
    }
    // `isPropM`: the sort of the type, reduced, and a block is not `True`.
    let a = crate::rules::term::dom_type(tc, dom);
    let full = s.var_eq_ctx(s.eq_count());
    let sb = tc.add_context_tele(&full, |tc| {
        crate::conversion::sorts::reduce_sort(tc, a.sort)
    })?;
    if sb.blocker().is_never() && tc.st.terms.view_sort(sb.ignore()).is_prop() {
        return Ok(vec![UnifyStep::SkipIrrelevantEquation { k }]);
    }
    Ok(Vec::new())
}

/// `basicUnifyStrategy` (`Unify.hs:276`).
///
/// When both sides are flexible variables, [`choose_flex`] decides which is
/// solved: a forced variable first, then an inserted or hidden one, then the
/// one bound later in the original telescope.  For `f a b refl = …` that is
/// `b := a` (`b` is bound later), and for `_∷_ {x} … : All P (x ∷ xs)` at
/// `All P (z ∷ zs)` it is `x := z` (the constructor's forced `x`), which is
/// what keeps the user's `z` a pattern variable (`Succeed/Issue1075`).
///
/// `isEtaVar` is restricted to a term that reduces to a bare `Var i []`;
/// upstream also accepts anything eta-equal to a variable.  Declining those is
/// a missing proposal, never a wrong one.  `eqUnLevel` is applied to both
/// sides first, as upstream's `Equal dom u v <- eqUnLevel (getEquality k s)`
/// (`Unify.hs:308`), so a `Level`-wrapped variable is a variable.
fn basic_unify_strategy(tc: &mut Tc<'_>, s: &UState, k: usize) -> TCM<Vec<UnifyStep>> {
    let n = s.eq_count();
    let dom = get_equality_dom(tc, s, k);
    let info = tc.st.terms.arg_info(tc.st.terms.dom(dom).info).clone();
    let a = crate::rules::term::dom_type(tc, dom);
    let Some(ha) = is_hom(tc, n, a) else {
        return Ok(Vec::new());
    };
    let (u, v) = (un_level(tc, s.eq_lhs[k]), un_level(tc, s.eq_rhs[k]));
    let (mi, mj) = tc.add_context_tele(&s.var_tel.clone(), |tc| {
        let mi = is_eta_var(tc, u, ha)?;
        let mj = is_eta_var(tc, v, ha)?;
        Ok::<_, crate::monad::base::TCErr>((mi, mj))
    })?;
    let sol = |i: u32, t: TermId, left: bool| UnifyStep::Solution {
        k,
        a: ha,
        info: info.clone(),
        i,
        u: t,
        left,
    };
    Ok(match (mi, mj) {
        // "Taken care of by checkEqualityStrategy": `x =?= x` is `Deletion`,
        // and under `--without-K` that is precisely the K rule.  Solving it
        // here would let `K P p refl = p _` through.
        (Some(i), Some(j)) if i == j => Vec::new(),
        (Some(i), Some(j)) if s.is_flexible(i) && s.is_flexible(j) => {
            let (Some(fi), Some(fj)) = (s.flex_of(i), s.flex_of(j)) else {
                return crate::monad::base::impossible();
            };
            match choose_flex(fi, i, fj, j) {
                // `firstTryLeft`: solve the left variable with the right term.
                FlexChoice::ChooseLeft => vec![sol(i, v, true), sol(j, u, false)],
                // `firstTryRight`.
                FlexChoice::ChooseRight | FlexChoice::ChooseEither => vec![sol(j, u, false), sol(i, v, true)],
            }
        }
        (Some(i), _) if s.is_flexible(i) => vec![sol(i, v, true)],
        (_, Some(j)) if s.is_flexible(j) => vec![sol(j, u, false)],
        _ => Vec::new(),
    })
}

/// `unLevel` of `eqUnLevel` (`Rules/LHS/Unify/Types.hs:56-60`):
///
/// ```haskell
/// unLevel (Level l) = reallyUnLevelView l
/// unLevel u         = return u
/// ```
///
/// Only the single-atom arm of `unLevelView` (`Max 0 [Plus 0 a]` is `a`) is
/// produced; every other level is left as it is.  Equivalent for every
/// reader of `eqUnLevel`'s output: `basicUnifyStrategy` and
/// `etaExpandVarStrategy` look only for a variable (`isEtaVar`, `Var i es`),
/// which `lsuc`/`lzero`/`_⊔_` applications never are, and `dataStrategy`
/// needs a data type, which `Level` is not.
fn un_level(tc: &mut Tc<'_>, u: TermId) -> TermId {
    let Term::Level(l) = tc.st.terms.view(u) else {
        return u;
    };
    let lv = tc.st.terms.level(l);
    match tc.st.terms.level_plus(l) {
        [p] if lv.constant == 0 && p.n == 0 => p.atom,
        _ => u,
    }
}

/// `literalStrategy` (`Unify.hs:382`).
///
/// ```haskell
/// ha <- fromMaybeMP $ isHom n a
/// (u, v) <- addContext (varTel s) $ reduce (u, v)
/// case (u , v) of
///   (Lit l1 , Lit l2)
///    | l1 == l2  -> return $ Deletion k ha u v
///    | otherwise -> return $ LitConflict k ha l1 l2
///   _ -> mzero
/// ```
///
/// `Literal`'s `Eq` is upstream's, including `doubleDenotEq` on floats (see
/// `agda_syntax::literal`), so two literals that are `/=` here are `/=` there.
fn literal_strategy(tc: &mut Tc<'_>, s: &UState, k: usize) -> TCM<Vec<UnifyStep>> {
    let n = s.eq_count();
    let dom = get_equality_dom(tc, s, k);
    let a = crate::rules::term::dom_type(tc, dom);
    let Some(ha) = is_hom(tc, n, a) else {
        return Ok(Vec::new());
    };
    let (u, v) = (s.eq_lhs[k], s.eq_rhs[k]);
    let (u, v) = tc.add_context_tele(&s.var_tel.clone(), |tc| {
        Ok::<_, crate::monad::base::TCErr>((
            crate::reduce::reduce(tc, u)?,
            crate::reduce::reduce(tc, v)?,
        ))
    })?;
    match (tc.st.terms.view(u), tc.st.terms.view(v)) {
        (Term::Lit(l1), Term::Lit(l2)) => {
            if tc.st.terms.literal(l1) == tc.st.terms.literal(l2) {
                Ok(vec![UnifyStep::Deletion { k, a: ha, u, v }])
            } else {
                Ok(vec![UnifyStep::LitConflict])
            }
        }
        _ => Ok(Vec::new()),
    }
}

/// `dataStrategy` (`Unify.hs:326`).
///
/// ```haskell
/// Equal (unDom -> a) u v <- eqConstructorForm =<< eqUnLevel =<< getReducedEqualityUnraised k s
/// sortOk <- reduce (getSort a) <&> \case Type{} -> True; Inf{} -> True; SSet{} -> True; _ -> False
/// case unEl a of
///   Def d es | sortOk -> do
///     npars <- catMaybesMP $ getNumberOfParameters d
///     let (pars, ixs) = splitAt npars $ mustAllApplyElims es
///     case (u, v) of
///       (Con c _ _, Con c' _ _) | c == c' -> return $ Injectivity k a d pars ixs c
///       (Con c _ _, Con c' _ _) -> return $ Conflict k a d pars u v
///       (Var i []  , v) -> ifOccursStronglyRigid i v $ return $ Cycle k a d pars i v
///       (u  , Var j []) -> ifOccursStronglyRigid j u $ return $ Cycle k a d pars j u
///       _ -> mzero
///   _ -> mzero
/// ```
///
/// `ifOccursStronglyRigid` first calls `forceNotFree`, which reduces `v`
/// further around the occurrences; that is not ported, and it only ever
/// *reveals* strongly rigid occurrences (a path of inductive constructors
/// survives reduction), so skipping it declines some `Cycle`s and invents
/// none.
fn data_strategy(tc: &mut Tc<'_>, s: &UState, k: usize) -> TCM<Vec<UnifyStep>> {
    use crate::syntax_internal::{Sort, Univ};
    // `getReducedEqualityUnraised k s`.
    let ctx = s.var_eq_ctx(k);
    let a0 = crate::rules::term::dom_type(tc, s.eq_tel.entries[k].dom);
    let (u, v) = (s.eq_lhs[k], s.eq_rhs[k]);
    let (u, v) = tc.add_context_tele(&s.var_tel.clone(), |tc| {
        Ok::<_, crate::monad::base::TCErr>((
            crate::reduce::reduce(tc, u)?,
            crate::reduce::reduce(tc, v)?,
        ))
    })?;
    // `eqConstructorForm`.
    let u = crate::monad::builtin::constructor_form(tc, u);
    let v = crate::monad::builtin::constructor_form(tc, v);
    let found = tc.add_context_tele(&ctx, |tc| {
        let t = crate::reduce::reduce(tc, a0.term)?;
        let sb = crate::conversion::sorts::reduce_sort(tc, a0.sort)?;
        let sort_ok = matches!(
            tc.st.terms.view_sort(sb.ignore()),
            Sort::Univ(Univ::UType | Univ::USSet, _) | Sort::Inf(..)
        );
        if !sort_ok {
            return Ok(None);
        }
        let a = Type {
            sort: a0.sort,
            term: t,
        };
        // `Def d es`, with `getNumberOfParameters d` defined: a `data` or
        // `record` type.  `isDataOrRecordType` splits the arguments the same
        // way (all of a record's arguments are parameters).
        if !matches!(tc.st.terms.view(t), Term::Def(..)) {
            return Ok(None);
        }
        crate::rules::lhs::is_data_or_record_type(tc, a)
    })?;
    let Some((_, d, pars, ixs)) = found else {
        return Ok(Vec::new());
    };
    Ok(match (tc.st.terms.view(u), tc.st.terms.view(v)) {
        (Term::Con(c1, _, _), Term::Con(c2, _, _)) => {
            if tc.st.terms.con_head(c1).name == tc.st.terms.con_head(c2).name {
                vec![UnifyStep::Injectivity {
                    k,
                    d,
                    pars,
                    ixs,
                    c: c1,
                }]
            } else {
                vec![UnifyStep::Conflict { u }]
            }
        }
        (Term::Var(i, _), _) if tc.st.terms.spine(u).is_empty() => {
            if occurs_strongly_rigid(tc, i, v)? {
                vec![UnifyStep::Cycle { u: v }]
            } else {
                Vec::new()
            }
        }
        (_, Term::Var(j, _)) if tc.st.terms.spine(v).is_empty() => {
            if occurs_strongly_rigid(tc, j, u)? {
                vec![UnifyStep::Cycle { u }]
            } else {
                Vec::new()
            }
        }
        _ => Vec::new(),
    })
}

/// `ifOccursStronglyRigid`'s test, without `forceNotFree`:
/// `varOccurrenceIn i u == Just (VarOcc StronglyRigid mod) | isRelevant mod`.
///
/// # Deviation from the Haskell original
///
/// Not [`crate::free::var_occurrence_in`].  Its `constructorFlexRig` makes an
/// occurrence strongly rigid only under a constructor applied to exactly
/// `size (conFields c)` arguments (`Free/Base.hs:243`), and upstream fills
/// `conFields` for *data* constructors too (`Rules/Data.hs:318`) — but this
/// port interns a data constructor's `ConHead` with no fields
/// (`rules/data.rs`), so every occurrence under an applied data constructor
/// reads `WeaklyRigid` there and no `Cycle` would ever fire.
///
/// So the walk is done here, reading the arity off the constructor's
/// definition instead: a path from the top of `u` to `Var i []` that passes
/// only through fully applied *inductive* constructors, each step through a
/// relevant argument (upstream composes the modalities along the path and asks
/// `isRelevant` of the result).  The top itself is `Unguarded`, so `u = Var i`
/// is not a cycle.  Nothing below a non-constructor is visited, which is where
/// upstream's strongly rigid paths end too; the arguments are not reduced, so
/// a path hidden behind a redex is missed, which only declines a `Cycle`.
///
/// Iterative: the walk follows the constructor nesting of a normal form.
fn occurs_strongly_rigid(tc: &mut Tc<'_>, i: u32, u: TermId) -> TCM<bool> {
    // Constructors bind nothing, so `i` means the same thing at every node.
    let mut work: Vec<TermId> = Vec::new();
    if let Some(args) = inductive_con_args(tc, u)? {
        work.extend(args);
    }
    while let Some(t) = work.pop() {
        match tc.st.terms.view(t) {
            Term::Var(j, _) if j == i && tc.st.terms.spine(t).is_empty() => return Ok(true),
            Term::Con(..) => {
                if let Some(args) = inductive_con_args(tc, t)? {
                    work.extend(args);
                }
            }
            _ => {}
        }
    }
    Ok(false)
}

/// For [`incomplete_at`]: might `ifOccursStronglyRigid i u` (`Unify.hs:366-372`)
/// propose a `Cycle`, with `u` already through `forceNotFree`?  `false`
/// certifies that it answers `mzero`.
///
/// Upstream asks `varOccurrenceIn i u == Just (VarOcc StronglyRigid mod)`
/// with `isRelevant mod`, where `varOccurrenceIn` aggregates *every*
/// occurrence: `addFlexRig` makes the result strongly rigid when one
/// occurrence is, and `addModality` relevant when one occurrence is
/// (`Free/Base.hs`).  So a `Cycle` needs both a strongly rigid occurrence
/// ([`may_occur_strongly_rigid_at`]) and a relevant one
/// ([`may_occur_relevantly`]); this answers `true` unless one of the two
/// certainly does not exist.
fn may_occur_strongly_rigid(tc: &mut Tc<'_>, i: u32, u: TermId) -> TCM<bool> {
    Ok(may_occur_strongly_rigid_at(tc, i, u)? && may_occur_relevantly(tc, i, u)?)
}

/// Is a constructor application `c es` a `StronglyRigid` step
/// (`constructorFlexRig`, `Free/Base.hs:243`)?  `CoInductive ->
/// WeaklyRigid`; `Inductive | size es == size fs -> StronglyRigid |
/// otherwise -> WeaklyRigid`.  A constructor this port cannot look up counts
/// as strongly rigid.
fn con_step_strongly_rigid(tc: &mut Tc<'_>, c: crate::syntax_internal::ConHeadId, n_elims: usize) -> bool {
    let name = tc.st.terms.con_head(c).name;
    let cdef = tc.st.def_id(name).and_then(|x| crate::opacity::visible_def(tc.st, &tc.env, x));
    match cdef.as_ref().map(|d| &d.the_def) {
        Some(Defn::Constructor(cd)) => {
            matches!(cd.inductive, agda_syntax::common::Induction::Inductive) && n_elims == cd.arity as usize
        }
        _ => true,
    }
}

/// Might some occurrence of `i` in `u` be `StronglyRigid` (any modality)?
///
/// The path to it must pass through at least one strongly rigid constructor
/// step and through nothing that composes to `WeaklyRigid` or `Flexible`
/// (`composeFlexRig`): a weakly rigid constructor, the arguments of a
/// variable, a `Def` or a meta, the body of a `Lam` (`Free/Generic.hs:155`).
/// A variable with a projection in its spine is `unSpine`d to a `Def` of the
/// projection first (`varOccurrenceIn` has a non-trivial `underFlexRig'`),
/// so it is weakly rigid.  Over-approximated: a `Pi`, sort or level answers
/// `true` as soon as `i` occurs in it at all.  Constructors bind nothing, so
/// `i` names the same variable throughout.
fn may_occur_strongly_rigid_at(tc: &mut Tc<'_>, i: u32, u: TermId) -> TCM<bool> {
    let mut work: Vec<(TermId, bool)> = vec![(u, false)];
    while let Some((t, sr)) = work.pop() {
        match tc.st.terms.view(t) {
            Term::Var(x, _) => {
                let projected = tc.st.terms.spine(t).iter().any(|e| matches!(e, Elim::Proj(..)));
                if sr && x == i && !projected {
                    return Ok(true);
                }
            }
            Term::Con(c, _, _) => {
                let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
                if !con_step_strongly_rigid(tc, c, es.len()) {
                    continue;
                }
                for e in es {
                    match e {
                        Elim::Apply(_, a) => work.push((a, true)),
                        Elim::IApply(x, y, r) => {
                            work.push((x, true));
                            work.push((y, true));
                            work.push((r, true));
                        }
                        Elim::Proj(..) => {}
                    }
                }
            }
            Term::DontCare(a) => work.push((a, sr)),
            Term::Pi(..) | Term::Sort(..) | Term::Level(..) => {
                if crate::free::free_in(&mut tc.st.terms, i, &t) {
                    return Ok(true);
                }
            }
            _ => {}
        }
    }
    Ok(false)
}

/// Might some occurrence of `i` in `u` be relevant?  An occurrence is
/// irrelevant when it sits in an argument whose `ArgInfo` is irrelevant
/// (`instance Free (Arg t)`'s `underModality`) or under a `DontCare`.
/// Upstream's elaborator also wraps a constructor argument whose type is a
/// `Prop` in `DontCare`; this port's does not, so such an argument (read as
/// [`con_args_not_dont_care`] reads it) counts as irrelevant here too.  Any
/// node other than an application spine answers `true` as soon as `i`
/// occurs in it.
fn may_occur_relevantly(tc: &mut Tc<'_>, i: u32, u: TermId) -> TCM<bool> {
    let mut work: Vec<TermId> = vec![u];
    while let Some(t) = work.pop() {
        let (head_hit, fibrant) = match tc.st.terms.view(t) {
            Term::Var(x, _) => (x == i, None),
            Term::Def(..) | Term::MetaV(..) => (false, None),
            Term::Con(c, _, _) => {
                let name = tc.st.terms.con_head(c).name;
                (false, con_args_not_dont_care(tc, name)?)
            }
            Term::DontCare(_) | Term::Lit(_) => continue,
            _ => {
                if crate::free::free_in(&mut tc.st.terms, i, &t) {
                    return Ok(true);
                }
                continue;
            }
        };
        if head_hit {
            return Ok(true);
        }
        let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
        for (k, e) in es.into_iter().enumerate() {
            match e {
                Elim::Apply(info, a) => {
                    if !agda_syntax::common::is_relevant(tc.st.terms.arg_info(info)) {
                        continue;
                    }
                    if let Some(f) = &fibrant {
                        if !f.get(k).copied().unwrap_or(true) {
                            continue;
                        }
                    }
                    work.push(a);
                }
                Elim::IApply(x, y, r) => {
                    work.push(x);
                    work.push(y);
                    work.push(r);
                }
                Elim::Proj(..) => {}
            }
        }
    }
    Ok(false)
}

/// The relevant arguments of `t`, when `t` is a fully applied constructor of
/// an inductive type — the positions `constructorFlexRig` calls
/// `StronglyRigid`.
///
/// "Relevant" is two conditions here, because upstream gets the second from
/// the term and this port does not.  The argument's `ArgInfo` must be
/// relevant (`Succeed`'s `t : .T → T`, `Fail/Issue8694`), and the
/// constructor's *domain* at that position must be a type in `Set`/`SSet`
/// (`Univ`/`Inf` of `UType`/`USSet`, read syntactically off the stored
/// constructor type).  Upstream's elaborator wraps an argument whose type is
/// a `Prop` in `DontCare`, so the occurrence below it is irrelevant
/// (`Fail/Issue8694-prop`'s `t (squash x)` prints as `t _`); this port's
/// does not, and without the sort check `x =?= t (squash x)` was a Cycle and
/// the absurd clause of `Issue8694-prop` a proof of `⊥`.  A domain sort that
/// is not syntactically one of those — a `Prop`, a meta, a stuck sort — is
/// not descended into.
fn inductive_con_args(tc: &mut Tc<'_>, t: TermId) -> TCM<Option<Vec<TermId>>> {
    let Term::Con(c, _, _) = tc.st.terms.view(t) else {
        return Ok(None);
    };
    let name = tc.st.terms.con_head(c).name;
    let Some(cdef) = tc.st.def_id(name).and_then(|x| crate::opacity::visible_def(tc.st, &tc.env, x)) else {
        return Ok(None);
    };
    let Defn::Constructor(cd) = &cdef.the_def else {
        return Ok(None);
    };
    if !matches!(cd.inductive, agda_syntax::common::Induction::Inductive) {
        return Ok(None);
    }
    let arity = cd.arity as usize;
    let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
    if es.len() != arity {
        return Ok(None);
    }
    let Some(not_dont_care) = con_args_not_dont_care(tc, name)? else {
        return Ok(None);
    };
    let mut out = Vec::with_capacity(es.len());
    for (k, e) in es.iter().enumerate() {
        let Elim::Apply(info, a) = e else {
            return Ok(None);
        };
        if !agda_syntax::common::is_relevant(tc.st.terms.arg_info(*info)) {
            continue;
        }
        if not_dont_care.get(k).copied().unwrap_or(false) {
            out.push(*a);
        }
    }
    Ok(Some(out))
}

/// For each argument of constructor `c`: would upstream's term have it *not*
/// wrapped in `DontCare`?
///
/// Upstream's elaborator puts an argument whose type is a `Prop` under
/// `DontCare`, and every analysis that walks constructor applications stops
/// there (`varOccurrenceIn` makes it irrelevant; `forcedVariables`,
/// `patternBindingForcedVars` and the termination checker's `termToPattern`
/// all answer `mempty` / `dotP` on `DontCare`).  This port's elaborator does
/// not wrap, so the walks ask this instead: `true` exactly when the
/// constructor's *domain* at that position is a type in `Set`/`SSet`
/// (`Univ`/`Inf` of `UType`/`USSet`, the stored sort reduced so that a solved
/// meta is read through).  A `Prop`, a meta, or a stuck sort is `false` —
/// stop, as at a `DontCare`.  `None` when `c` is not a constructor here or its
/// type has fewer domains than its arity.
///
/// Readers: the Cycle walk ([`inductive_con_args`], `Fail/Issue8694-prop`),
/// [`crate::forcing`] (`Fail/Issue8699Prop`: an index variable under a `Prop`
/// constructor argument must not be forced) and
/// [`pattern_binding_forced_vars`].
pub(crate) fn con_args_not_dont_care(
    tc: &mut Tc<'_>,
    c: crate::syntax_internal::QNameId,
) -> TCM<Option<Vec<bool>>> {
    use crate::syntax_internal::{Sort, Univ};
    let Some(cdef) = tc.st.def_id(c).and_then(|x| crate::opacity::visible_def(tc.st, &tc.env, x)) else {
        return Ok(None);
    };
    let Defn::Constructor(cd) = &cdef.the_def else {
        return Ok(None);
    };
    let arity = cd.arity as usize;
    let cty = cdef.ty.get();
    // The constructor's full type is `pars → args → D …`; its last `arity`
    // domains are the arguments' (a data type's target is never a `Pi`).
    let (tel, _) = crate::telescope::tele_view(&mut tc.st.terms, cty);
    if tel.len() < arity {
        return Ok(None);
    }
    let doms: Vec<crate::syntax_internal::DomId> =
        tel.entries[tel.len() - arity..].iter().map(|e| e.dom).collect();
    let mut out = Vec::with_capacity(arity);
    for d in doms {
        let dom = *tc.st.terms.dom(d);
        let fibrant_type = match dom.sort {
            None => false,
            Some(s) => {
                let sb = crate::conversion::sorts::reduce_sort(tc, s)?;
                sb.blocker().is_never()
                    && matches!(
                        tc.st.terms.view_sort(sb.ignore()),
                        Sort::Univ(Univ::UType | Univ::USSet, _)
                            | Sort::Inf(Univ::UType | Univ::USSet, _)
                    )
            }
        };
        out.push(fibrant_type);
    }
    Ok(Some(out))
}

/// `etaExpandVarStrategy` (`Unify.hs:398`).
///
/// ```haskell
/// Equal (unDom -> a) u v <- eqUnLevel =<< getReducedEquality k s
/// shouldEtaExpand u v a s `mplus` shouldEtaExpand v u a s
/// ```
///
/// `isSingletonRecord` is approximated from below by "the record has no
/// fields": a record with fields that are themselves all singletons is not
/// recognised, which only declines a proposal.
fn eta_expand_var_strategy(tc: &mut Tc<'_>, s: &UState, k: usize) -> TCM<Vec<UnifyStep>> {
    let (u, v) = (s.eq_lhs[k], s.eq_rhs[k]);
    let (u, v) = tc.add_context_tele(&s.var_tel.clone(), |tc| {
        Ok::<_, crate::monad::base::TCErr>((
            crate::reduce::reduce(tc, u)?,
            crate::reduce::reduce(tc, v)?,
        ))
    })?;
    let mut out = Vec::new();
    for (x, y) in [(u, v), (v, u)] {
        if let Some(step) = should_eta_expand(tc, s, x, y)? {
            out.push(step);
        }
    }
    Ok(out)
}

/// `shouldEtaExpand (Var i es) v a s`.
fn should_eta_expand(
    tc: &mut Tc<'_>,
    s: &UState,
    x: TermId,
    other: TermId,
) -> TCM<Option<UnifyStep>> {
    let Term::Var(i, _) = tc.st.terms.view(x) else {
        return Ok(None);
    };
    if !s.is_flexible(i) {
        return Ok(None);
    }
    let es: Vec<Elim> = tc.st.terms.spine(x).to_vec();
    // `allProjElims es`.
    if !es.iter().all(|e| matches!(e, Elim::Proj(..))) {
        return Ok(None);
    }
    let m = s.var_count();
    // `k = varCount s - 1 - i`, and `getVarTypeUnraised k s` is stated in the
    // first `k` entries of `varTel`.
    let kpos = m - 1 - i as usize;
    let prefix = crate::syntax_internal::Tele {
        entries: s.var_tel.entries[..kpos].to_vec(),
    };
    let b0 = crate::rules::term::dom_type(tc, s.var_tel.entries[kpos].dom);
    let b = tc.add_context_tele(&prefix, |tc| crate::reduce::reduce(tc, b0.term))?;
    // `isEtaRecordType b`.
    let Term::Def(d, _) = tc.st.terms.view(b) else {
        return Ok(None);
    };
    if !crate::conversion::is_eta_record(tc, d) {
        return Ok(None);
    }
    let bes: Vec<Elim> = tc.st.terms.spine(b).to_vec();
    let Some(args) = crate::conversion::all_apply_elims(&bes) else {
        return Ok(None);
    };
    let pars: Vec<TermId> = args.iter().map(|(_, t)| *t).collect();
    let is_rec_con = match tc.st.terms.view(other) {
        Term::Con(c, _, _) => is_record_constructor(tc, c),
        _ => false,
    };
    if es.is_empty() && !is_rec_con && !is_fieldless_record(tc, d) {
        return Ok(None);
    }
    Ok(Some(UnifyStep::EtaExpandVar { i, d, pars }))
}

/// The reason a stuck search is left uncertified when an equation mentions a
/// variable of the ambient context (a module parameter, or a variable of an
/// enclosing clause).  `rules::def` recognises it and re-checks the
/// definition with the context flattened into the problem, as upstream's
/// `checkLeftHandSide` always does (`Rules/LHS.hs:726-737`).
pub const AMBIENT_PARAMETER_STUCK: &str =
    "index unification: an equation mentions a module parameter, which only a flattened \
     left-hand side can refine";

/// [`incomplete_at`]'s answer for an equation at an eta record type that
/// [`certainly_not_eta_var`] could not settle.
const ETA_RECORD_EQUATION: &str =
    "an equation at an eta record type: isEtaVar and the eta strategies are approximated";

/// For [`incomplete_at`]: is the weak-head-normal side `x` certainly not
/// something `isEtaVar` recognises?  `Some(is_record_con)` when certain,
/// `None` when it might be one.
///
/// `isEtaVarG` (`Records.hs`) succeeds only on a variable, on a lambda at a
/// function type, and on a record constructor every argument of which is
/// (recursively) an eta-expanded projection of the same variable; on any
/// other head it is `mzero`.  So a record constructor with one argument whose
/// weak head is a definition, literal, sort, `Pi`, level, meta, `DontCare` or
/// data constructor is certainly not one; nested record constructors and
/// variables are left uncertain.
pub(crate) fn certainly_not_eta_var(tc: &mut Tc<'_>, x: TermId) -> TCM<Option<bool>> {
    let rigid = |tc: &mut Tc<'_>, t: TermId| match tc.st.terms.view(t) {
        Term::Con(c, _, _) => !is_record_constructor(tc, c),
        Term::Def(..)
        | Term::Lit(_)
        | Term::Sort(_)
        | Term::Pi(..)
        | Term::Level(_)
        | Term::MetaV(..)
        | Term::DontCare(_) => true,
        Term::Var(..) | Term::Lam(..) | Term::Dummy(..) => false,
    };
    match tc.st.terms.view(x) {
        Term::Con(c, _, _) if is_record_constructor(tc, c) => {
            let args: Vec<TermId> =
                tc.st.terms.spine(x).iter().filter_map(|e| e.is_apply()).collect();
            for a in args {
                let a = crate::reduce::whnf(tc, a)?.ignore();
                if rigid(tc, a) {
                    return Ok(Some(true));
                }
            }
            Ok(None)
        }
        _ if rigid(tc, x) => Ok(Some(false)),
        _ => Ok(None),
    }
}

/// Could upstream's `completeStrategyAt k s` propose a step at equation `k`
/// of `s` that this port's does not?  `Some(why)` when it might.
///
/// This is what certifies a stuck search as upstream's `UnifyStuck`.  The
/// strategies here are upstream's, in upstream's order, except for the gaps
/// listed in the module documentation; each gap is a proposal upstream may
/// make and this port does not, and each is guarded here by a condition that
/// holds whenever the gap could matter:
///
/// * `isEtaVar` (`basicUnifyStrategy`) is ported for bare variables only;
///   upstream also recognises an eta-expanded variable at a function type or
///   an eta record type.  Guard: the equation's type is a `Pi` or an eta
///   record.
/// * `etaExpandEquationStrategy`'s `usesCopatterns` and `isSingletonRecord`
///   are approximated.  Guard: an eta record type, as above.
/// * `etaExpandVarStrategy`'s `isSingletonRecord` is approximated.  Guard: a
///   side that is a variable (under projections) of eta record type.
/// * (`eqUnLevel` used to be listed here; it is [`un_level`] now.)
/// * `dataStrategy`'s `forceNotFree` (and this port's unreduced walk in
///   [`occurs_strongly_rigid`]) can miss a `Cycle`.  Guard: one side is a
///   variable free in the other.
/// * `injectivePragmaStrategy` / `injectiveTypeConStrategy`
///   (`TypeConInjectivity`).  Guard: both sides are applications of the same
///   definition, and that definition is `INJECTIVE` (the
///   `--injective-type-constructors` option is refused by the front end).
/// * `simplifySizesStrategy`.  Guard: `--sized-types` is on at all.
/// * A metavariable as the type or as a side: this port's `pureConversion`
///   differs from upstream's around metas ([`Pure::WouldBlock`]).
///
/// Every guard over-approximates "the gap could matter", so `None` is only
/// ever answered where the two searches propose the same steps.
fn incomplete_at(tc: &mut Tc<'_>, s: &UState, k: usize, depth: u32) -> TCM<Option<&'static str>> {
    // Upstream's `checkLeftHandSide` puts the ambient context (the module
    // parameters) into the problem as inserted variable patterns, so for it
    // those variables are flexible; this port leaves them ambient and rigid
    // (see `rules::lhs::check_left_hand_side`).  An equation that mentions
    // one may well be solvable upstream.
    //
    // Not so in the higher-dimensional problem of `Injectivity` (`depth > 0`):
    // there upstream too runs `unifyIndices` under `addContext (varTel s)`
    // with only `hduTel` flexible (`Unify.hs:582`), so every variable past
    // the inner `varTel` — the outer problem's and the module's alike — is
    // rigid on both sides.  The outer search checks its own equations.
    // Nor where the caller says the ambient context is rigid upstream too
    // (`ColdEnv::ambient_rigid`).
    //
    // Asked *first*, before the guards on the equation's type: this answer
    // is the one that sends `rules::def` to re-check with the context
    // flattened into the problem, which is upstream's own shape, and in which
    // the type guards below are asked again.  Behind the eta-record guard it
    // was never reached for `p₁ ≡ p₂` at module parameters `p₁ p₂ : Σ A B`
    // (stdlib's `Data.Product.Properties`).
    let (u, v) = (s.eq_lhs[k], s.eq_rhs[k]);
    let n = s.var_count() as u32;
    if depth == 0
        && !tc.env.cold.ambient_rigid
        && (!crate::free::all_free_var(&mut tc.st.terms, |x| x < n, &u)
            || !crate::free::all_free_var(&mut tc.st.terms, |x| x < n, &v))
    {
        return Ok(Some(AMBIENT_PARAMETER_STUCK));
    }
    // The equation's type, as `getReducedEqualityUnraised k s` states it.
    let ctx = s.var_eq_ctx(k);
    let a0 = crate::rules::term::dom_type(tc, s.eq_tel.entries[k].dom);
    // An equation at `Level` needs no guard of its own: `eqUnLevel` is
    // [`un_level`], applied where upstream applies it.
    let why = tc.add_context_tele(&ctx, |tc| {
        let a = crate::reduce::whnf(tc, a0.term)?.ignore();
        Ok::<_, crate::monad::base::TCErr>(match tc.st.terms.view(a) {
            // Decided below, once the sides are in hand.
            Term::Pi(..) => None,
            Term::MetaV(..) => Some("an equation at an unsolved type"),
            Term::Def(d, _) if crate::conversion::is_eta_record(tc, d) => {
                Some(ETA_RECORD_EQUATION)
            }
            _ => None,
        })
    })?;
    // At an eta record type the gaps are `isEtaVar` (`basicUnifyStrategy`)
    // and `etaExpandEquationStrategy`'s `usesCopatterns` /
    // `isSingletonRecord`.  Both close when a side reduces to a record
    // constructor none of whose arguments can be an eta-expanded variable:
    // `shouldProject (Con c _ _) = isRecordConstructor c` (`Unify.hs:447`)
    // makes the `orM` true whatever the approximated disjuncts say, and
    // `isEtaVarG` (`Records.hs`) is `mzero` on any side that is not a
    // variable, a record constructor of such sides, or a lambda.
    if why == Some(ETA_RECORD_EQUATION) {
        let (u, v) = (s.eq_lhs[k], s.eq_rhs[k]);
        let exact = tc.add_context_tele(&s.var_tel.clone(), |tc| {
            let mut some_con = false;
            for x in [u, v] {
                let x = crate::reduce::whnf(tc, x)?.ignore();
                match certainly_not_eta_var(tc, x)? {
                    Some(is_con) => some_con |= is_con,
                    None => return Ok::<_, crate::monad::base::TCErr>(false),
                }
            }
            Ok(some_con)
        })?;
        if !exact {
            return Ok(why);
        }
    } else if why.is_some() {
        return Ok(why);
    }
    let (u, v) = (s.eq_lhs[k], s.eq_rhs[k]);
    // At a function type, `isEtaVar` applies the side to fresh variables;
    // [`is_eta_var`] answers exactly unless the applied side reduces to a
    // variable (its arguments are then compared as bare variables only) or to
    // a record constructor (`isEtaVar`'s eta-record case).
    for x in [u, v] {
        if eta_var_walk_uncertain(tc, s, k, x)? {
            return Ok(Some("an equation at a function type: isEtaVar's Pi case is approximated"));
        }
    }
    let (u, v) = tc.add_context_tele(&s.var_tel.clone(), |tc| {
        Ok::<_, crate::monad::base::TCErr>((
            crate::reduce::whnf(tc, u)?.ignore(),
            crate::reduce::whnf(tc, v)?.ignore(),
        ))
    })?;
    // A metavariable side reaches upstream's search only through Deletion's
    // `pureBlockOrEqualTerm` (`Unify.hs:535`): every other strategy needs a
    // variable, a constructor, a literal or a definition head on the side it
    // inspects, and `etaExpandEquationStrategy`'s `shouldProject` reads
    // `MetaV` as `False` (`:455`).  Deletion is proposed only at a
    // homogeneous equation (`checkEqualityStrategy`'s `isHom`, `:379`), so
    // at a heterogeneous one the side's being a meta changes nothing.
    let hom = {
        let dom = get_equality_dom(tc, s, k);
        let a = crate::rules::term::dom_type(tc, dom);
        is_hom(tc, s.eq_count(), a).is_some()
    };
    for (x, other) in [(u, v), (v, u)] {
        match tc.st.terms.view(x) {
            Term::MetaV(..) if hom => return Ok(Some("an equation with an unsolved side")),
            Term::Var(i, _) => {
                let es: Vec<Elim> = tc.st.terms.spine(x).to_vec();
                // A strongly rigid occurrence needs a constructor on top of
                // `other`, and reduction cannot put one above a neutral, so
                // only a constructor-headed `other` can hide a `Cycle`.
                //
                // Upstream's test runs on `forceNotFree {i} other`; so does
                // this one, and only an occurrence that might be strongly
                // rigid there keeps the gap open.
                if es.is_empty()
                    && matches!(tc.st.terms.view(other), Term::Con(..))
                    && crate::free::free_in(&mut tc.st.terms, i, &other)
                {
                    let xs = agda_utils::var_set::VarSet::singleton(i as usize);
                    let (_, forced) = tc.add_context_tele(&s.var_tel.clone(), |tc| {
                        crate::free::reduce::force_not_free(tc, &xs, other)
                    })?;
                    if may_occur_strongly_rigid(tc, i, forced)? {
                        return Ok(Some("a variable free in the other side: the Cycle check is approximated"));
                    }
                }
                if es.iter().all(|e| matches!(e, Elim::Proj(..))) {
                    let m = s.var_count();
                    let Some(kpos) = m.checked_sub(i as usize + 1) else {
                        // A variable of the ambient context, outside the
                        // unification problem: never flexible.
                        continue;
                    };
                    let prefix = crate::syntax_internal::Tele {
                        entries: s.var_tel.entries[..kpos].to_vec(),
                    };
                    let b0 = crate::rules::term::dom_type(tc, s.var_tel.entries[kpos].dom);
                    let b = tc.add_context_tele(&prefix, |tc| crate::reduce::whnf(tc, b0.term))?.ignore();
                    match tc.st.terms.view(b) {
                        Term::Def(d, _) if crate::conversion::is_eta_record(tc, d) => {
                            return Ok(Some("a variable of eta record type: etaExpandVar is approximated"));
                        }
                        Term::MetaV(..) => return Ok(Some("a variable of unsolved type")),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    if let (Term::Def(f, _), Term::Def(g, _)) = (tc.st.terms.view(u), tc.st.terms.view(v)) {
        if f == g {
            // `injectivePragmaStrategy` is [`injective_pragma_strategy`]; it
            // proposes nothing where its port is narrower than upstream (a
            // head this module cannot see, a spine that is not all `Apply`).
            let injective = tc
                .st
                .def_id(f)
                .and_then(|i| tc.st.definition(i))
                .is_none_or(|d| d.injective);
            let visible = tc
                .st
                .def_id(f)
                .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
                .is_some();
            let all_apply = |tc: &Tc<'_>, t: TermId| {
                crate::conversion::all_apply_elims(tc.st.terms.spine(t)).is_some()
            };
            if injective && !(visible && all_apply(tc, u) && all_apply(tc, v)) {
                return Ok(Some(
                    "an injective head on both sides that TypeConInjectivity's port does not take",
                ));
            }
        }
    }
    Ok(None)
}

/// For [`incomplete_at`]: at equation `k`, is the side `u` one that
/// `isEtaVar` might recognise where [`is_eta_var`] does not?
///
/// Only a function type matters (elsewhere the two agree, the eta-record case
/// being guarded separately).  `u` is applied to fresh variables while the
/// type is a `Pi`, exactly as `isEtaVar` does; the answer is "certainly not
/// an eta variable" when some stage reduces to a head that is neither a
/// variable nor a record constructor and is not a `Pi` stage that continues.
/// Bounded by [`ETA_VAR_PI_LIMIT`]; past it, uncertain.
fn eta_var_walk_uncertain(tc: &mut Tc<'_>, s: &UState, k: usize, u: TermId) -> TCM<bool> {
    let n = s.eq_count();
    let dom = get_equality_dom(tc, s, k);
    let a = crate::rules::term::dom_type(tc, dom);
    let Some(mut a) = is_hom(tc, n, a) else {
        // Heterogeneous: `basicUnifyStrategy` does not reach `isEtaVar`.
        return Ok(false);
    };
    let mut ctx = s.var_tel.clone();
    let mut u = u;
    let mut depth: u32 = 0;
    loop {
        let here = ctx.clone();
        // `isEtaVarG`'s first arm, `(Var i' es', _) -> areEtaVarElims (var i')
        // b es' es` (`Records.hs:984`), tried at every level as upstream
        // does.  Here `es` is `depth` applications to the fresh variables
        // `depth-1 … 0`.  [`is_eta_var`] answers exactly when `es'` has a
        // projection or the wrong length (upstream: `mzero`) or its arguments
        // are those bare variables (upstream: the same `i'`).  It
        // approximates only an argument that is not a bare variable, which
        // upstream's recursive `isEtaVarG` may still accept as an
        // eta-expansion of one.
        let var_case = tc.add_context_tele(&here, |tc| {
            let bu = crate::reduce::whnf(tc, u)?.ignore();
            let Term::Var(_, _) = tc.st.terms.view(bu) else {
                return Ok::<_, crate::monad::base::TCErr>(None);
            };
            let es: Vec<Elim> = tc.st.terms.spine(bu).to_vec();
            if es.len() != depth as usize || es.iter().any(|e| !matches!(e, Elim::Apply(..))) {
                return Ok(Some(false));
            }
            for e in &es {
                let Elim::Apply(_, w) = e else { return Ok(Some(true)) };
                let bw = crate::reduce::whnf(tc, *w)?.ignore();
                if !(matches!(tc.st.terms.view(bw), Term::Var(..)) && tc.st.terms.spine(bw).is_empty()) {
                    return Ok(Some(true));
                }
            }
            Ok(Some(false))
        })?;
        if let Some(uncertain) = var_case {
            return Ok(uncertain);
        }
        let step = tc.add_context_tele(&here, |tc| {
            let ba = crate::reduce::whnf(tc, a.term)?.ignore();
            let Term::Pi(dom, cod) = tc.st.terms.view(ba) else {
                return Ok::<_, crate::monad::base::TCErr>(None);
            };
            Ok(Some((dom, cod)))
        })?;
        let Some((dom, cod)) = step else {
            // Not (or no longer) a function type.  At depth 0 this is not a
            // `Pi` equation at all: nothing to decide here.
            if depth == 0 {
                return Ok(false);
            }
            let bu = tc.add_context_tele(&here, |tc| crate::reduce::whnf(tc, u))?.ignore();
            return Ok(match tc.st.terms.view(bu) {
                Term::Var(..) => true,
                Term::Con(c, _, _) => is_record_constructor(tc, c),
                Term::MetaV(..) => true,
                _ => false,
            });
        };
        if depth >= ETA_VAR_PI_LIMIT {
            return Ok(true);
        }
        let info = tc.st.terms.dom(dom).info;
        let u1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, u);
        let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
        u = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, u1, &[Elim::Apply(info, v0)]);
        a = crate::conversion::open_abs_type(tc, cod);
        ctx.extend(cod.name, dom);
        depth += 1;
    }
}

/// `isJust <$> isRecordConstructor (conName c)`.
fn is_record_constructor(tc: &Tc<'_>, c: crate::syntax_internal::ConHeadId) -> bool {
    let name = tc.st.terms.con_head(c).name;
    let Some(cdef) = tc.st.def_id(name).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) else {
        return false;
    };
    let Defn::Constructor(cd) = &cdef.the_def else {
        return false;
    };
    matches!(
        tc.st.def_id(cd.data_name).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)).map(|d| d.the_def.clone()),
        Some(Defn::Record(_))
    )
}

/// The fieldless case of `isSingletonRecord`: a record with no fields has
/// exactly one value.
fn is_fieldless_record(tc: &Tc<'_>, d: crate::syntax_internal::QNameId) -> bool {
    match tc.st.def_id(d).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)).map(|d| d.the_def.clone()) {
        Some(Defn::Record(rd)) => rd.fields.is_empty(),
        _ => false,
    }
}

/// `checkEqualityStrategy` (`Unify.hs:373`).
///
/// ```haskell
/// let Equal (unDom -> a) u v = getEquality k s
/// ha <- fromMaybeMP $ isHom n a
/// return $ Deletion k ha u v
/// ```
fn check_equality_strategy(tc: &mut Tc<'_>, s: &UState, k: usize) -> TCM<Vec<UnifyStep>> {
    let n = s.eq_count();
    let dom = get_equality_dom(tc, s, k);
    let a = crate::rules::term::dom_type(tc, dom);
    let Some(ha) = is_hom(tc, n, a) else {
        return Ok(Vec::new());
    };
    Ok(vec![UnifyStep::Deletion {
        k,
        a: ha,
        u: s.eq_lhs[k],
        v: s.eq_rhs[k],
    }])
}

/* -------------------------------------------------------------------------- */
/* The engine                                                                 */
/* -------------------------------------------------------------------------- */

/// `UnificationResult' UnifyState` for one step, plus what it told
/// `tellUnifySubst`.
/// What a `Solution` step `tell`s besides `unifySubst` (`Unify.hs:916-919`):
/// `unifyProof` and `unifySolutionPerm`.  Read only by the left inverse.
#[derive(Clone)]
pub(crate) struct SolutionOut {
    /// `unifyProof`: `varΓ', eqΓ' ⊢ σ : eqΓ[ρ]`, `solveEq`'s substitution.
    pub(crate) proof: PatSubst,
    /// `unifySolutionPerm`: `instantiateTelescope`'s reordering of `varTel`,
    /// on de Bruijn levels.
    pub(crate) perm: agda_utils::Permutation,
}

/// A step as `digestUnifyLog` (`Unify/LeftInverse.hs:58`) sees it.
#[derive(Clone, Copy, Debug)]
pub(crate) enum LogStep {
    /// `DSolution k _ fx _ side`: `k` the equation, `i` the variable's
    /// de Bruijn index, `left` the side.
    Solution { k: usize, i: u32, left: bool },
    /// `DEtaExpandVar fx _ _`.
    EtaExpandVar,
    /// `Deletion`, `TypeConInjectivity`: `Left (Illegal step)`.
    Illegal(StepWhy),
    /// Every other step: `Left (UnsupportedYet step)`.
    Unsupported(StepWhy),
}

/// What `explainStep` (`Unify/LeftInverse.hs:476`) reads of a step that has
/// no left inverse: the step's kind and, for `Injectivity`, its
/// `injectConstructor`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StepWhy {
    Injectivity(crate::syntax_internal::ConHeadId),
    Deletion,
    Conflict,
    LitConflict,
    Cycle,
    EtaExpandEquation,
    SkipIrrelevantEquation,
    StripSizeSuc,
    TypeConInjectivity,
}

/// One `(UnificationStep s step output, s')` of `UnifyLog`
/// (`Unify/Types.hs:433`).
#[derive(Clone)]
pub(crate) struct LogEntry {
    pub(crate) before: UState,
    pub(crate) step: LogStep,
    /// `unifySubst output`, when the step has one.
    pub(crate) subst: Option<PatSubst>,
    pub(crate) sol: Option<SolutionOut>,
    pub(crate) after: UState,
}

/// The unifier's log and its initial state, as `buildLeftInverse s0 log`
/// takes them (`Unify.hs:256`).  Kept only under `--cubical-compatible`, the
/// one condition under which `getTauInv` reads it.
#[derive(Clone)]
pub struct UnifyLog {
    pub(crate) initial: UState,
    pub(crate) entries: Vec<LogEntry>,
}

impl std::fmt::Debug for UnifyLog {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "UnifyLog({} steps)", self.entries.len())
    }
}

impl UnifyStep {
    /// `digestUnifyLog`'s view of the step.
    fn digest(&self) -> LogStep {
        match self {
            UnifyStep::Solution { k, i, left, .. } => LogStep::Solution {
                k: *k,
                i: *i,
                left: *left,
            },
            UnifyStep::EtaExpandVar { .. } => LogStep::EtaExpandVar,
            UnifyStep::Deletion { .. } => LogStep::Illegal(StepWhy::Deletion),
            UnifyStep::Injectivity { c, .. } => LogStep::Unsupported(StepWhy::Injectivity(*c)),
            UnifyStep::Conflict { .. } => LogStep::Unsupported(StepWhy::Conflict),
            UnifyStep::Cycle { .. } => LogStep::Unsupported(StepWhy::Cycle),
            UnifyStep::LitConflict => LogStep::Unsupported(StepWhy::LitConflict),
            UnifyStep::EtaExpandEquation { .. } => LogStep::Unsupported(StepWhy::EtaExpandEquation),
            UnifyStep::StripSizeSuc { .. } => LogStep::Unsupported(StepWhy::StripSizeSuc),
            UnifyStep::TypeConInjectivity { .. } => LogStep::Illegal(StepWhy::TypeConInjectivity),
            UnifyStep::SkipIrrelevantEquation { .. } => {
                LogStep::Unsupported(StepWhy::SkipIrrelevantEquation)
            }
        }
    }
}

enum StepOut {
    /// `Unifies s'`, with the step's `unifySubst` (`varTel s' ⊢ rho : varTel s`)
    /// when it has one — only `Solution` and `EtaExpandVar` do.
    Unifies(UState, Option<PatSubst>, Option<SolutionOut>),
    NoUnify(crate::monad::base::NegativeUnification),
    Blocked(Blocker),
    Stuck(StuckWhy),
}

/// Why a step was stuck.
#[derive(Clone, Debug)]
enum StuckWhy {
    /// Upstream's own `UnifyStuck err` for this very step; `None` is
    /// `UnifyStuck []`, `Some` names the `UnificationFailure` (and carries
    /// it, while error rendering records).
    Upstream(Option<(&'static str, Option<std::rc::Rc<crate::error_pretty::UnifFailure>>)>),
    /// This port declined a step upstream might have taken (or answered
    /// differently): a refusal, which makes the whole search uncertified.
    Port(&'static str),
}

/// `unify s rightToLeftStrategy` (`Unify.hs:893`), with its
/// `tryUnifyStepsAndContinue` loop made explicit.
///
/// ```haskell
/// unify s strategy =
///     if isUnifyStateSolved s then return $ Unifies s
///     else tryUnifyStepsAndContinue (strategy s)
/// ```
///
/// `rightToLeftStrategy` (`Unify.hs:243`) offers every strategy at the last
/// equation, then every strategy at the one before, and so on;
/// `foldListT tryUnifyStep failure` takes the proposals in that order and
///
/// * stops at the first that `Unifies` (and the loop continues from the new
///   state) or ends in `NoUnify`;
/// * otherwise remembers a `UnifyBlocked` — the result is blocked if any
///   proposal was, on all their blockers (`unblockOnEither`);
/// * otherwise collects the `UnifyStuck` reasons.
///
/// The proposals are generated lazily, as `ListT` does: a strategy is only
/// consulted once every earlier proposal has failed.
fn unify(tc: &mut Tc<'_>, k_rule: KRule, s0: UState, depth: u32) -> TCM<UnifyResult> {
    let mut s = s0;
    // `unifySubst` of the log so far: `varTel s ⊢ sigma : varTel s0`.
    let mut sigma = PatSubst::Id;
    // Every step makes the problem smaller in upstream's well-founded order;
    // the counter turns a bug here into a refusal rather than a hang.
    let mut fuel: u32 = 100_000;
    // The first step this port declined for a reason of its own
    // (`StuckWhy::Port`), in any state.  Upstream might have taken that step
    // and gone down another path, so a stuck end is then not certified.
    let mut port: Option<&'static str> = None;
    // Every state the search passed through, with the lowest equation index
    // it scanned (the search runs right to left).  Read only on a stuck end.
    let mut visited: Vec<(UState, usize)> = Vec::new();
    // `runUnifyLogT`'s log, for `buildLeftInverse`: kept only where
    // `getTauInv` can read it (`--cubical-compatible`, the outer search).
    let mut log: Option<Box<UnifyLog>> =
        if depth == 0 && tc.st.pragma_options().cubical_compatible_option() {
            Some(Box::new(UnifyLog {
                initial: s.clone(),
                entries: Vec::new(),
            }))
        } else {
            None
        };
    loop {
        if s.eq_count() == 0 {
            // `isUnifyStateSolved`.
            return Ok(UnifyResult::Unifies {
                tel: s.var_tel,
                sigma,
                log,
            });
        }
        fuel = fuel.saturating_sub(1);
        if fuel == 0 {
            return Ok(UnifyResult::Stuck("index unification did not terminate"));
        }
        let mut blocked: Option<Blocker> = None;
        let mut stuck: Vec<&'static str> = Vec::new();
        // `errs` of this state's `UnifyStuck errs`, upstream's failures in
        // the order the proposals were tried (`err1 ++! err2`).
        let mut errs: Option<Vec<std::rc::Rc<crate::error_pretty::UnifFailure>>> = Some(Vec::new());
        let mut next: Option<(UState, Option<PatSubst>, Option<SolutionOut>, LogStep)> = None;
        let mut scanned_to: usize = 0;
        'search: for k in (0..s.eq_count()).rev() {
            for strat in COMPLETE_STRATEGY {
                let steps = propose(tc, &s, k, strat)?;
                for step in steps {
                    let name = step.name();
                    let digest = step.digest();
                    let out = unify_step(tc, k_rule, &s, step, depth)?;
                    // Same shape and justification as `RAGDA_COVER_DEBUG`:
                    // env-gated, one `var_os` per step.
                    if std::env::var_os("RAGDA_UNIFY_DEBUG").is_some() {
                        let what = match &out {
                            StepOut::Unifies(..) => "unifies",
                            StepOut::NoUnify(_) => "no-unify",
                            StepOut::Blocked(_) => "blocked",
                            StepOut::Stuck(StuckWhy::Upstream(None)) => "stuck",
                            StepOut::Stuck(StuckWhy::Upstream(Some((w, _)))) => w,
                            StepOut::Stuck(StuckWhy::Port(w)) => w,
                        };
                        eprintln!(
                            "UNIFYDEBUG depth={depth} eqs={} k={k} {strat:?} {name}: {what}",
                            s.eq_count()
                        );
                    }
                    match out {
                        StepOut::Unifies(s2, rho, sol) => {
                            next = Some((s2, rho, sol, digest));
                            scanned_to = k;
                            break 'search;
                        }
                        StepOut::NoUnify(neg) => return Ok(UnifyResult::NoUnify(neg)),
                        StepOut::Blocked(b) => {
                            blocked = Some(match blocked {
                                None => b,
                                Some(b0) => b0.either(b),
                            });
                        }
                        StepOut::Stuck(StuckWhy::Upstream(why)) => {
                            if let Some((why, rec)) = why {
                                stuck.push(why);
                                match rec {
                                    Some(r) => {
                                        if let Some(es) = errs.as_mut() {
                                            es.push(r);
                                        }
                                    }
                                    None => errs = None,
                                }
                            }
                        }
                        StepOut::Stuck(StuckWhy::Port(why)) => {
                            port.get_or_insert(why);
                            stuck.push(why);
                        }
                    }
                }
            }
        }
        match next {
            Some((s2, rho, sol, digest)) => {
                if let Some(l) = log.as_mut() {
                    // `writeUnifyLog (UnificationStep s step output, s')`.
                    l.entries.push(LogEntry {
                        before: s.clone(),
                        step: digest,
                        subst: rho.clone(),
                        sol,
                        after: s2.clone(),
                    });
                }
                if let Some(rho) = rho {
                    // `tellUnifySubst`: `UnifyOutput`'s `<>` composes the
                    // later substitution after the earlier one.
                    let old = std::mem::replace(&mut sigma, PatSubst::Id);
                    sigma = compose_pat_subst(tc, rho, old)?;
                }
                // Kept for certifying a stuck end; read on no other path.
                visited.push((std::mem::replace(&mut s, s2), scanned_to));
            }
            None => {
                if let Some(b) = blocked {
                    return Ok(UnifyResult::Blocked(b));
                }
                if std::env::var_os("RAGDA_UNIFY_DEBUG").is_some() {
                    let r = |d| agda_syntax::common::pretty::render(&d);
                    let vt: Vec<String> = s
                        .var_tel
                        .entries
                        .iter()
                        .enumerate()
                        .map(|(j, e)| {
                            let t = crate::rules::term::dom_type(tc, e.dom);
                            format!(
                                "{}{}:{}",
                                if s.flex[j].is_some() { "" } else { "!" },
                                j,
                                r(crate::pretty::raw_type(&tc.st.terms, t))
                            )
                        })
                        .collect();
                    eprintln!("UNIFYDEBUG stuck varTel=[{}]", vt.join(", "));
                    for k in 0..s.eq_count() {
                        let dom = s.eq_tel.entries[k].dom;
                        let t = crate::rules::term::dom_type(tc, dom);
                        eprintln!(
                            "UNIFYDEBUG stuck eq{k}: {} =?= {} : {}",
                            r(crate::pretty::raw_term(&tc.st.terms, s.eq_lhs[k])),
                            r(crate::pretty::raw_term(&tc.st.terms, s.eq_rhs[k])),
                            r(crate::pretty::raw_type(&tc.st.terms, t))
                        );
                    }
                }
                let first = stuck.first().copied().unwrap_or(
                    "index unification is stuck: no unification rule applies to any equation",
                );
                if let Some(why) = port {
                    return Ok(UnifyResult::Stuck(why));
                }
                // The final state was scanned in full.
                visited.push((s, 0));
                // Any equation that mentions the ambient context wins over
                // every other gap: it is the answer that makes `rules::def`
                // re-check in upstream's flattened shape (see
                // [`incomplete_at`]), where the other gaps are asked again.
                let mut uncertified = None;
                for (st, lo) in &visited {
                    for k in *lo..st.eq_count() {
                        if let Some(why) = incomplete_at(tc, st, k, depth)? {
                            if std::env::var_os("RAGDA_UNIFY_DEBUG").is_some() {
                                eprintln!("UNIFYDEBUG uncertified at eqs={} k={k}: {why}", st.eq_count());
                            }
                            if why == AMBIENT_PARAMETER_STUCK {
                                return Ok(UnifyResult::Stuck(why));
                            }
                            uncertified.get_or_insert(first);
                        }
                    }
                }
                if let Some(first) = uncertified {
                    return Ok(UnifyResult::Stuck(first));
                }
                let errs = if crate::error_pretty::recording(tc) { errs } else { None };
                return Ok(UnifyResult::UnificationStuck(first, errs));
            }
        }
    }
}

/// `unifyStep` (`Unify.hs:529`).
fn unify_step(
    tc: &mut Tc<'_>,
    k_rule: KRule,
    s: &UState,
    step: UnifyStep,
    depth: u32,
) -> TCM<StepOut> {
    match step {
        UnifyStep::Deletion { k, a, u, v } => deletion_step(tc, k_rule, s, k, a, u, v),
        UnifyStep::Solution { k, a, info, i, u, .. } => solution_step(tc, s, k, a, &info, i, u, true),
        UnifyStep::Injectivity {
            k,
            d,
            pars,
            ixs,
            c,
        } => injectivity_step(tc, k_rule, s, k, d, &pars, &ixs, c, depth),
        UnifyStep::Conflict { u } | UnifyStep::Cycle { u } => {
            // `case u of Con h _ _ -> ifM (consOfHIT h) (UnifyStuck []) (NoUnify …)`;
            // anything else is `__IMPOSSIBLE__` upstream, a refusal here.
            // `NoUnify $ UnifyConflict …` (`Unify.hs:675`) for a conflict,
            // `NoUnify $ UnifyCycle …` (`Unify.hs:684`) for a cycle.
            let neg = if matches!(step, UnifyStep::Cycle { .. }) {
                crate::monad::base::NegativeUnification::UnifyCycle
            } else {
                crate::monad::base::NegativeUnification::UnifyConflict
            };
            match tc.st.terms.view(u) {
                Term::Con(h, _, _) if !cons_of_hit(tc, h) => Ok(StepOut::NoUnify(neg)),
                _ => Ok(StepOut::Stuck(StuckWhy::Port("index unification: Conflict or Cycle at a higher inductive type"))),
            }
        }
        // `NoUnify $ UnifyConflict (varTel s) (Lit l) (Lit l')` (`Unify.hs:754`).
        UnifyStep::LitConflict => Ok(StepOut::NoUnify(crate::monad::base::NegativeUnification::UnifyConflict)),
        UnifyStep::SkipIrrelevantEquation { k } => {
            // `solveEq k (DontCare $ unArg $ lhs !! k) s`.
            let u = tc.st.terms.dont_care(Tier::Scratch, s.eq_lhs[k]);
            Ok(StepOut::Unifies(solve_eq(tc, k, u, s.clone()), None, None))
        }
        UnifyStep::EtaExpandVar { i, d, pars } => eta_expand_var_step(tc, s, i, d, &pars),
        UnifyStep::EtaExpandEquation { k, d, pars } => {
            eta_expand_equation_step(tc, s, k, d, &pars)
        }
        UnifyStep::StripSizeSuc { k, u, v } => strip_size_suc_step(tc, s, k, u, v),
        UnifyStep::TypeConInjectivity { k, d, us, vs } => type_con_injectivity_step(tc, s, k, d, &us, &vs),
    }
}

/// `unifyStep s Deletion{…}`, `Unify.hs:530-547`:
///
/// ```haskell
/// isReflexive <- addContext (varTel s) $ lift $ pureBlockOrEqualTerm a u v
/// withoutK <- withoutKOption
/// splitOnStrict <- viewTC eSplitOnStrict
/// case isReflexive of
///   Left block   -> return $ UnifyBlocked block
///   Right False  -> return $ UnifyStuck []
///   Right True | withoutK && not splitOnStrict
///                -> return $ UnifyStuck [UnifyReflexiveEq (varTel s) a u]
///   Right True   -> do
///     let (s', sigma) = solveEq k u s
///     tellUnifyProof sigma
///     Unifies <$> lensEqTel reduce s'
/// ```
///
/// Reflexivity is decided *first* and under both policies, as upstream does,
/// so that the `--without-K` refusal is only ever reported for an equation
/// that really is reflexive.
fn deletion_step(
    tc: &mut Tc<'_>,
    k_rule: KRule,
    s: &UState,
    k: usize,
    a: Type,
    u: TermId,
    v: TermId,
) -> TCM<StepOut> {
    let r = tc.add_context_tele(&s.var_tel.clone(), |tc| pure_block_or_equal_term(tc, a, u, v))?;
    Ok(match r {
        Pure::Blocked(b) => StepOut::Blocked(b),
        Pure::Unequal => StepOut::Stuck(StuckWhy::Upstream(None)),
        Pure::WouldBlock => StepOut::Stuck(StuckWhy::Port(
            "index unification's Deletion step: the two sides are equal only by solving a \
             metavariable or postponing a constraint, where upstream's pureConversion blocks",
        )),
        // `UnifyStuck [UnifyReflexiveEq (varTel s) a u]`.
        Pure::Equal if !k_rule.deletion_allowed() => {
            let rec = crate::error_pretty::unif_failure_reflexive(tc, &s.var_tel, a.term, u);
            StepOut::Stuck(StuckWhy::Upstream(Some((k_rule.why_deletion(), rec))))
        }
        Pure::Equal => {
            let s1 = solve_eq(tc, k, u, s.clone());
            let eq_tel = map_tele_types(tc, &s1.var_tel, &s1.eq_tel, false)?;
            StepOut::Unifies(UState { eq_tel, ..s1 }, None, None)
        }
    })
}

/// `unifyStep s (Injectivity k a d pars ixs c)` (`Unify.hs:551-660`),
/// including the higher-dimensional unification.
///
/// Equation `k` is `c us =?= c vs : D pars ixs`.  The constructor's argument
/// telescope `ctel` and target indices `cixs` are read off its type at
/// `pars`, and then
///
/// ```haskell
/// let hduTel = eqTel1 `abstract` ctel
/// res <- lift $ addContext (varTel s) $ unifyIndices' … hduTel (allFlexVars …)
///          (raise (size ctel) dtype) (raise (size ctel) ixs) cixs
/// ```
///
/// generalises the given indices `ixs` to `cixs`.  For a data type with no
/// indices that is the immediate `([], []) -> Unifies (tel, idS, …)`, and what
/// is left is plain decomposition.  For an indexed one it is a real
/// unification problem, one level up.
///
/// * `NoUnify` is `__IMPOSSIBLE__` upstream ("`cong c1 …` and `cong c2 …`
///   don't even have the same type"); here it is a refusal.
/// * `UnifyStuck` falls back to "ignore the higher-dimensional equations and
///   simplify the equation as in the non-indexed case" **only**
///   `unless withoutK`.  That fallback is the K rule, and taking it under
///   `--without-K` is what let `test/Fail/WithoutK5.agda`'s
///   `weak-K refl .refl refl refl = refl` through once.
/// * `Unifies (eqTel1', rho0)` splits `rho0` into the part for `eqTel1` and
///   the part for `ctel`, and builds the new equation telescope
///   `eqTel1' ++ eqTel2[x ↦ c (rho0 ctel)]`.
///
/// The new left- and right-hand sides are upstream's `Match.matchPatterns`
/// of `rho` against the old ones; see [`match_eq_values`].
#[allow(clippy::too_many_arguments)]
fn injectivity_step(
    tc: &mut Tc<'_>,
    k_rule: KRule,
    s: &UState,
    k: usize,
    d: crate::syntax_internal::QNameId,
    pars: &[TermId],
    ixs: &[TermId],
    c: crate::syntax_internal::ConHeadId,
    depth: u32,
) -> TCM<StepOut> {
    // `ifM (consOfHIT $ conName c) (return $ UnifyStuck []) $ do`.
    if cons_of_hit(tc, c) {
        return Ok(StepOut::Stuck(StuckWhy::Upstream(None)));
    }
    let eq_tel1 = crate::syntax_internal::Tele {
        entries: s.eq_tel.entries[..k].to_vec(),
    };
    let eq_tel2 = crate::syntax_internal::Tele {
        entries: s.eq_tel.entries[k + 1..].to_vec(),
    };
    let ctx1 = s.var_eq_ctx(k);

    // `ctype = defType cdef `piApply` pars`, `TelV ctel ctarget <- telView ctype`.
    let cname = tc.st.terms.con_head(c).name;
    let Some(cty) = tc.st.def_id(cname).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)).map(|d| d.ty.get())
    else {
        return Ok(StepOut::Stuck(StuckWhy::Port("index unification: a constructor not in the signature")));
    };
    let Some(ctype) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, cty, pars) else {
        return Ok(StepOut::Stuck(StuckWhy::Port("index unification: a constructor type with too few parameters")));
    };
    let (ctel, ctarget) = tc.add_context_tele(&ctx1, |tc| {
        crate::telescope::tele_view_up_to_m(tc, usize::MAX, ctype)
    })?;
    let nc = ctel.len();
    // `cixs = case unEl ctarget of Def d' es | d == d' -> drop (length pars) args`.
    let cixs: Vec<TermId> = {
        let Term::Def(d2, _) = tc.st.terms.view(ctarget.term) else {
            return Ok(StepOut::Stuck(StuckWhy::Port("index unification: a constructor target that is not its data type")));
        };
        if d2 != d {
            return Ok(StepOut::Stuck(StuckWhy::Port("index unification: a constructor target that is not its data type")));
        }
        let es: Vec<Elim> = tc.st.terms.spine(ctarget.term).to_vec();
        let Some(args) = crate::conversion::all_apply_elims(&es) else {
            return Ok(StepOut::Stuck(StuckWhy::Port("index unification: a constructor target with a projection")));
        };
        args.iter().skip(pars.len()).map(|(_, u)| *u).collect()
    };
    // `dtype <- (`piApply` pars) . defType <$> getConstInfo d`.
    let Some(dty) = tc.st.def_id(d).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)).map(|d| d.ty.get()) else {
        return Ok(StepOut::Stuck(StuckWhy::Port("index unification: a data type not in the signature")));
    };
    let Some(dtype) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, dty, pars) else {
        return Ok(StepOut::Stuck(StuckWhy::Port("index unification: a data type with too few parameters")));
    };
    if ixs.len() != cixs.len() {
        return Ok(StepOut::Stuck(StuckWhy::Port("index unification: index count mismatch at a constructor")));
    }

    // The higher-dimensional unification problem.
    let mut hdu_tel = eq_tel1.clone();
    hdu_tel.entries.extend(ctel.entries.iter().copied());
    let res = if ixs.is_empty() {
        UnifyResult::Unifies {
            tel: hdu_tel.clone(),
            sigma: PatSubst::Id,
            log: None,
        }
    } else if depth >= HDU_DEPTH_LIMIT {
        return Ok(StepOut::Stuck(StuckWhy::Port(
            "index unification: higher-dimensional unification nested too deeply",
        )));
    } else {
        let rho = raise_s(&mut tc.st.terms, nc as u32);
        let dtype_r = apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, dtype);
        let ixs_r: Vec<TermId> = ixs
            .iter()
            .map(|u| apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, *u))
            .collect();
        let var_tel = s.var_tel.clone();
        tc.add_context_tele(&var_tel, |tc| {
            // `notforced = replicate (size hduTel) NotForced` (`Unify.hs:582`).
            unify_indices_at(tc, k_rule, &hdu_tel, dtype_r, &ixs_r, &cixs, &[], depth + 1)
        })?
    };
    // `(eqTel1', rho1, ceq's arguments)`.
    let ctel_pats = tele_patterns(tc, &ctel);
    let (eq_tel1p, rho1, cargs) = match res {
        UnifyResult::NoUnify(_) => {
            return Ok(StepOut::Stuck(StuckWhy::Port(
                "index unification: higher-dimensional unification ended in a conflict",
            )))
        }
        UnifyResult::Blocked(b) => return Ok(StepOut::Blocked(b)),
        UnifyResult::Stuck(_) | UnifyResult::UnificationStuck(..) if !k_rule.without_k => {
            // "If not --without-K, we can simply ignore the higher-dimensional
            //  equations and simplify the equation as in the non-indexed case."
            (hdu_tel, PatSubst::raise(nc as u32), ctel_pats)
        }
        // `UnifyStuck [UnifyIndicesNotVars …]` (`Unify.hs:634`), which is
        // upstream's answer exactly when the inner search is certainly stuck
        // there as well.
        //
        // ```haskell
        // UnifyStuck _ -> let n           = eqCount s
        //                     Equal (unDom -> a) u v = getEquality k s
        //                 in return $ UnifyStuck [UnifyIndicesNotVars
        //                      (varTel s `abstract` eqTel s) a
        //                      (raise n u) (raise n v) (raise (n-k) ixs)]
        // ```
        //
        // `getEquality`'s type is `flattenTel`'s: the equation's own, raised
        // past itself and the later equations (by `n - k`).
        UnifyResult::UnificationStuck(..) => {
            let rec = if crate::error_pretty::recording(tc) {
                let n = s.eq_count() as u32;
                let kk = k as u32;
                let a0 = crate::rules::term::dom_type(tc, s.eq_tel.entries[k].dom).term;
                let a = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n - kk, a0);
                let u = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n, s.eq_lhs[k]);
                let v = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n, s.eq_rhs[k]);
                let ixs_r: Vec<TermId> = ixs
                    .iter()
                    .map(|x| crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n - kk, *x))
                    .collect();
                let mut tel = s.var_tel.clone();
                tel.entries.extend(s.eq_tel.entries.iter().copied());
                crate::error_pretty::unif_failure_indices_not_vars(tc, &tel, a, u, v, &ixs_r)
            } else {
                None
            };
            return Ok(StepOut::Stuck(StuckWhy::Upstream(Some((k_rule.why_injectivity(), rec)))));
        }
        UnifyResult::Stuck(_) => return Ok(StepOut::Stuck(StuckWhy::Port(k_rule.why_injectivity()))),
        UnifyResult::Unifies { tel, sigma: rho0, .. } => {
            // `(rho1, rho2) = splitS (size ctel) rho0`, and `applySubst rho2
            // (teleNamedArgs ctel)` is `rho0` on `ctel`'s own variables,
            // which are its first `size ctel` entries.
            let rho1 = PatSubst::drop(nc as u32, rho0.clone())?;
            let mut cargs = Vec::with_capacity(ctel_pats.len());
            for q in ctel_pats {
                cargs.push(map_named_arg_m(tc, q, |tc, q| {
                    apply_pat_subst_pattern(tc, &rho0, q)
                })?);
            }
            (tel, rho1, cargs)
        }
    };
    // `ceq = ConP c noConPatternInfo …`, `rho3 = consS ceq rho1`.
    let ceq = Pattern::ConP(c, con_pattern_info(false, None), cargs.into_boxed_slice());
    let rho3 = PatSubst::cons(ceq, rho1);
    let eq_tel2p = rho3.apply_tele(tc, &eq_tel2)?;
    let mut eq_telp = eq_tel1p;
    eq_telp.entries.extend(eq_tel2p.entries.iter().copied());
    let rho = PatSubst::lift(eq_tel2.len() as u32, rho3);
    let eq_telp = map_tele_types(tc, &s.var_tel, &eq_telp, false)?;

    // `ps = applySubst rho $ teleNamedArgs $ eqTel s`, matched against the
    // old sides.
    let mut ps = Vec::with_capacity(s.eq_count());
    for q in tele_patterns(tc, &s.eq_tel) {
        ps.push(apply_pat_subst_pattern(tc, &rho, q.thing.thing)?);
    }
    let n2 = eq_telp.len();
    let var_tel = s.var_tel.clone();
    let matched = tc.add_context_tele(&var_tel, |tc| {
        let l = match_eq_values(tc, &ps, &s.eq_lhs, n2)?;
        let r = match_eq_values(tc, &ps, &s.eq_rhs, n2)?;
        Ok::<_, crate::monad::base::TCErr>((l, r))
    })?;
    let (Some(eq_lhs), Some(eq_rhs)) = matched else {
        // `__IMPOSSIBLE__` upstream.
        return Ok(StepOut::Stuck(StuckWhy::Port(
            "index unification: the sides of an equation did not match its injectivity step",
        )));
    };
    Ok(StepOut::Unifies(
        UState {
            var_tel: s.var_tel.clone(),
            flex: s.flex.clone(),
            eq_tel: eq_telp,
            eq_lhs,
            eq_rhs,
        },
        None,
        None,
    ))
}

/// `Match.matchPatterns ps vs`, read back as
/// `reverse $ Match.matchedArgs __IMPOSSIBLE__ n matched`: the value of each
/// of the `n` pattern variables, in telescope order (entry `j` is variable
/// `n - 1 - j`).
///
/// The patterns are the ones an `Injectivity` step builds — variables, dot
/// patterns, and the constructor pattern of the decomposed equation — so this
/// is the fragment of `matchPattern` they need: a variable binds, a dot or
/// literal pattern binds nothing, a constructor pattern reduces the value to
/// constructor form and descends.  Anything else, or a value that does not
/// reduce to the expected constructor, is `None`: upstream's `__IMPOSSIBLE__`,
/// and a refusal here.
///
/// The descent is an explicit worklist; the pattern depth follows the
/// substitution `rho`, which the hdu built from the index terms.
fn match_eq_values(
    tc: &mut Tc<'_>,
    ps: &[DeBruijnPattern],
    vs: &[TermId],
    n: usize,
) -> TCM<Option<Vec<TermId>>> {
    if ps.len() != vs.len() {
        return Ok(None);
    }
    let mut out: Vec<Option<TermId>> = vec![None; n];
    let mut work: Vec<(DeBruijnPattern, TermId)> =
        ps.iter().cloned().zip(vs.iter().copied()).rev().collect();
    while let Some((p, v)) = work.pop() {
        match p {
            Pattern::VarP(_, x) => {
                let Some(slot) = out.get_mut(x.index as usize) else {
                    return Ok(None);
                };
                *slot = Some(v);
            }
            Pattern::DotP(..) | Pattern::LitP(..) => {}
            Pattern::ConP(c, _, qs) => {
                let b = crate::reduce::whnf(tc, v)?;
                let w = crate::monad::builtin::constructor_form(tc, b.ignore());
                let Term::Con(c2, _, _) = tc.st.terms.view(w) else {
                    return Ok(None);
                };
                if tc.st.terms.con_head(c2).name != tc.st.terms.con_head(c).name {
                    return Ok(None);
                }
                let es: Vec<Elim> = tc.st.terms.spine(w).to_vec();
                let Some(args) = crate::conversion::all_apply_elims(&es) else {
                    return Ok(None);
                };
                if args.len() != qs.len() {
                    return Ok(None);
                }
                for (q, (_, a)) in qs.into_vec().into_iter().zip(args).rev() {
                    work.push((q.thing.thing, a));
                }
            }
            Pattern::ProjP(..) | Pattern::IApplyP(..) | Pattern::DefP(..) => return Ok(None),
        }
    }
    let mut res = Vec::with_capacity(n);
    for j in 0..n {
        match out[n - 1 - j] {
            Some(v) => res.push(v),
            None => return Ok(None),
        }
    }
    Ok(Some(res))
}

/// `unifyStep s EtaExpandVar{…}` (`Unify.hs:679-710`).
///
/// ```haskell
/// let delta = _recTel recd `apply` pars
///     c     = _recConHead recd
/// let (varTel', rho) = expandTelescopeVar (varTel s) (m-1-i) delta c
/// tellUnifySubst $ rho
/// return $ Unifies $ UState
///   { varTel = varTel', eqTel = applyPatSubst rho $ eqTel s
///   , eqLHS = applyPatSubst rho $ eqLHS s, eqRHS = applyPatSubst rho $ eqRHS s }
/// ```
///
/// The local-rewriting guard (`UnifyVarInRewriteEta`) is for
/// `--local-rewriting`, outside ragda's scope.
fn eta_expand_var_step(
    tc: &mut Tc<'_>,
    s: &UState,
    i: u32,
    d: crate::syntax_internal::QNameId,
    pars: &[TermId],
) -> TCM<StepOut> {
    let Some(Defn::Record(rd)) = tc.st.def_id(d).and_then(|x| crate::opacity::visible_def(tc.st, &tc.env, x)).map(|x| x.the_def.clone())
    else {
        return crate::monad::base::impossible();
    };
    let (rtel, c) = (rd.tel.clone(), rd.con_head);
    if pars.len() > rtel.len() {
        return Ok(StepOut::Stuck(StuckWhy::Port("index unification: a record applied to too many parameters")));
    }
    let delta = crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &rtel, pars);
    let m = s.var_count();
    let (var_tel, rho) = expand_telescope_var(tc, &s.var_tel, m - 1 - i as usize, &delta, c)?;
    let eq_tel = rho.apply_tele(tc, &s.eq_tel)?;
    let mut eq_lhs = Vec::with_capacity(s.eq_lhs.len());
    for &u in &s.eq_lhs {
        eq_lhs.push(rho.apply_term(tc, u)?);
    }
    let mut eq_rhs = Vec::with_capacity(s.eq_rhs.len());
    for &v in &s.eq_rhs {
        eq_rhs.push(rho.apply_term(tc, v)?);
    }
    // `flexVars = projectFlexible ++ liftFlexibles nfields (flexVars s)`.
    let flex = propagate_flex(tc, s, &rho, var_tel.len(), true)?;
    Ok(StepOut::Unifies(
        UState {
            var_tel,
            flex,
            eq_tel,
            eq_lhs,
            eq_rhs,
        },
        Some(rho),
        None,
    ))
}

/// `expandTelescopeVar gamma k delta c` (`Telescope.hs:395`).
///
/// `Γ = Γ₁(x : D pars)Γ₂` with `|Γ₁| = k`, `Γ₁ ⊢ Δ` the record's field
/// telescope and `c` its constructor.  Returns `Γ' = Γ₁ΔΓ₂[x ↦ c Δ]` and
/// `Γ' ⊢ ρ : Γ`.
///
/// Lives here rather than in [`crate::telescope`] for the reason
/// [`instantiate_telescope`] does: its result is a [`PatSubst`].
fn expand_telescope_var(
    tc: &mut Tc<'_>,
    gamma: &Telescope,
    k: usize,
    delta: &Telescope,
    c: crate::syntax_internal::ConHeadId,
) -> TCM<(Telescope, PatSubst)> {
    let nd = delta.len() as u32;
    let ts1 = &gamma.entries[..k];
    let xa = gamma.entries[k];
    let ts2 = crate::syntax_internal::Tele {
        entries: gamma.entries[k + 1..].to_vec(),
    };
    // `a = raise (size delta) (snd <$> xa)`: `Γ₁Δ ⊢ D pars`.
    let xa_dom = *tc.st.terms.dom(xa.dom);
    let rho_up = raise_s(&mut tc.st.terms, nd);
    let a_dom = apply_subst_dom(&mut tc.st.terms, Tier::Scratch, rho_up, xa.dom);
    let a_ty = crate::rules::term::dom_type(tc, a_dom);
    let a_info = tc.st.terms.arg_info(xa_dom.info).clone();
    let cpi = Box::new(ConPatternInfo {
        info: PatternInfoId(0),
        record: true,
        fall_through: false,
        ty: Some(agda_syntax::common::Arg::new(a_info, a_ty)),
        lazy: true,
        // `noConPatternInfo`'s `conPPrio = empty` (`Syntax/Internal.hs:807`).
        prio: 0,
    });
    // `cargs = map (setOrigin Inserted) $ teleNamedArgs delta`.
    let cargs = tele_patterns(tc, delta);
    let cdelta = Pattern::ConP(c, cpi, cargs.into_boxed_slice());
    // `rho0 = consS cdelta $ raiseS (size delta)`: `Γ₁Δ ⊢ ρ₀ : Γ₁(x : D pars)`.
    let rho0 = PatSubst::cons(cdelta, PatSubst::raise(nd));
    let rho = PatSubst::lift(ts2.len() as u32, rho0.clone());
    let gamma2p = rho0.apply_tele(tc, &ts2)?;
    let mut entries = ts1.to_vec();
    entries.extend(delta.entries.iter().copied());
    entries.extend(gamma2p.entries.iter().copied());
    Ok((crate::syntax_internal::Tele { entries }, rho))
}

/* -------------------------------------------------------------------------- */
/* Solution                                                                   */
/* -------------------------------------------------------------------------- */

/// `solutionStep` (`Unify.hs:743`).
///
/// Before the variable is instantiated, `patternBindingForcedVars` turns the
/// solution `u` into a *pattern* that binds as many of the forced variables
/// occurring in it as possible, in non-forced positions:
///
/// ```haskell
/// let forcedVars = IntMap.fromList [ (flexVar fi, getModality fi) | fi <- flexVars s
///                                                                 , flexForced fi == Forced ]
/// (p, bound) <- lift $ patternBindingForcedVars forcedVars u
/// let dotSub = foldr composeS idS [ inplaceS i (dotP (Var i [])) | i <- IntMap.keys bound ]
/// s <- return $! s { varTel = updModality (getModality fi) bound (varTel s) }
/// …
///   Just (s', sub, perm) -> do
///     let rho = sub `composeS` dotSub
///     tellUnifySubst rho
///     let (s'', sigma) = solveEq k (applyPatSubst rho u) s'
/// ```
///
/// So solving `z := A ∧⁺ B` where `A` and `B` are forced arguments of the
/// constructor being split makes `z` the lazy constructor pattern
/// `(_∧⁺_ A B)` binding them, and their own positions dot patterns — which
/// is how a user's constructor pattern at that position is matched rather than
/// left as a missing case (`Succeed/Issue1075`).  `eMakeCase` (interactive
/// case splitting) is not ported, so the forced map is never emptied for it.
///
/// The `--local-rewriting` guard (`UnifyVarInRewrite`) is outside ragda's
/// scope.
#[allow(clippy::too_many_arguments)]
fn solution_step(
    tc: &mut Tc<'_>,
    s: &UState,
    k: usize,
    a: Type,
    eq_info: &ArgInfo,
    i: u32,
    u: TermId,
    retry: bool,
) -> TCM<StepOut> {
    use agda_syntax::common as c;
    let m = s.var_count() as u32;
    if i >= m {
        return crate::monad::base::impossible();
    }
    let Some(fi) = s.flex_of(i).cloned() else {
        return crate::monad::base::impossible();
    };

    // `patternBindingForcedVars forcedVars u`, with `forcedVars | inMakeCase
    // = IntMap.empty`: "If we're doing make-case we ignore forced variables.
    // This is safe since we take the result of unification and build user
    // clauses that will be checked again with forcing turned on."
    let in_make_case = tc.env.flags.make_case();
    let forced_vars: Vec<(u32, c::Modality)> = (0..m)
        .filter(|_| !in_make_case)
        .filter_map(|x| {
            s.flex_of(x)
                .filter(|f| f.forced)
                .map(|f| (x, f.info.modality.clone()))
        })
        .collect();
    let var_tel0 = s.var_tel.clone();
    let (p, bound) = if forced_vars.is_empty() {
        (Pattern::DotP(PatternInfoId(0), u), Vec::new())
    } else {
        tc.add_context_tele(&var_tel0, |tc| pattern_binding_forced_vars(tc, &forced_vars, u))?
    };
    // `dotSub`: each newly bound forced variable becomes a dot pattern of
    // itself, so that it is bound exactly once — inside `p`.
    let mut dot_sub = PatSubst::Id;
    for (x, _) in &bound {
        let ix = inplace_dot(tc, *x);
        dot_sub = compose_pat_subst(tc, ix, dot_sub)?;
    }
    // `updModality (getModality fi) bound (varTel s)`: a variable whose
    // binding site moved takes the modality of the variable it is now bound
    // under, composed with its position there.
    let var_tel = if bound.is_empty() {
        var_tel0
    } else {
        update_modality(tc, &var_tel0, &fi.info.modality, &bound)
    };

    // `getVarType (m-1-i) s`: the *flattened* entry, so it lives in all of Γ.
    let Some(dom_i) = crate::telescope::var_type(&mut tc.st.terms, Tier::Scratch, &var_tel, i)
    else {
        return crate::monad::base::impossible();
    };
    let a2 = crate::rules::term::dom_type(tc, dom_i);
    let varmod = tc
        .st
        .terms
        .arg_info(tc.st.terms.dom(dom_i).info)
        .modality
        .clone();

    // "Check that the type of the variable is equal to the type of the equation
    //  (not just a subtype), otherwise we cannot instantiate (see Issue 2407)."
    let equal_types = tc.add_context_tele(&var_tel, |tc| pure_block_or_equal_type(tc, a, a2))?;

    // The modality the solution has to be usable at (#2640).  Upstream:
    //
    //   mod = applyUnless (shapeIrrelevant `moreRelevant` eqrel) (setRelevance eqrel)
    //       $ applyUnless (usableQuantity envmod) (setQuantity zeroQuantity)
    //       $ varmod
    let eqmod = &eq_info.modality;
    let envmod = tc.env.cold.modality.clone();
    let mut md = varmod.clone();
    if !c::usable_quantity(&envmod) {
        c::set_quantity_mod(c::zero_quantity(), &mut md);
    }
    if !c::more_relevant(&c::shape_irrelevant(), &eqmod.relevance) {
        c::set_relevance_mod(eqmod.relevance.clone(), &mut md);
    }
    // `eusable <- addContext (varTel s) $ runExceptT $ usableMod mod u;
    //  caseEitherM (return eusable) (return . UnifyBlocked) $ \ usable -> …`
    // (`Unify.hs:892`): a meta in the solution that is unusable *and* open
    // blocks this step only; the unifier then tries the other steps
    // (`tryUnifyStepsAndContinue`), one of which can solve or promote the
    // meta.  Propagating the `PatternErr` instead aborted the whole clause
    // (TypeTopology's `TypeTopology.SigmaDiscrete`: a twin meta made at
    // quantity 0 while checking the type, promoted upstream by the
    // occurs check of a later `Deletion` step).
    let usable = match tc.add_context_tele(&var_tel, |tc| crate::rules::data::usable_mod(tc, &md, u)) {
        Ok(b) => b,
        Err(crate::monad::base::TCErr::PatternErr(b)) => return Ok(StepOut::Blocked(b)),
        Err(e) => return Err(e),
    };

    // "We need a Flat equality to solve a Flat variable."
    if !c::more_cohesion(eqmod.cohesion, varmod.cohesion) {
        return Ok(StepOut::Stuck(StuckWhy::Port("index unification: Solution needs a flat equation to solve a flat variable")));
    }
    match equal_types {
        Err(b) => return Ok(StepOut::Blocked(b)),
        // `Right False -> return $ UnifyStuck []` (`Unify.hs:904`): a rigid
        // mismatch is upstream's own answer (`Fail/UnificationAndSubtyping`:
        // `x : D s'` against an equation at `D s`).
        Ok(Some(false)) => return Ok(StepOut::Stuck(StuckWhy::Upstream(None))),
        Ok(None) => return Ok(StepOut::Stuck(StuckWhy::Port("index unification: Solution, but whether the variable's type is the equation's type needs a meta solved (Issue 2407)"))),
        // `Right True -> return $! UnifyStuck [UnifyUnusableModality …]`
        // (`Unify.hs:922`).  This port's `usableMod` is not vouched for, but
        // where it errs upstream's usable branch is `solveVar`, which fails
        // on the normalised problem too when the solution certainly mentions
        // the variable (normalising only removes occurrences; see the
        // `UnifyRecursiveEq` arm below): stuck either way (`Fail/Issue291b`,
        // `u ≡ runit (♯ u)`).
        Ok(Some(true)) if !usable => {
            let empty = crate::syntax_internal::Tele::empty();
            let vt = map_tele_types(tc, &empty, &var_tel, true)?;
            let u2 = tc.add_context_tele(&vt, |tc| crate::reduce::normalise(tc, u))?;
            if recursive_eq_certain(tc, &vt, i, u2) {
                return Ok(StepOut::Stuck(StuckWhy::Upstream(None)));
            }
            return Ok(StepOut::Stuck(StuckWhy::Port("index unification: Solution, but the solution is not usable at the variable's modality")));
        }
        Ok(Some(true)) => {}
    }

    // `solveVar (m-1-i) p s`.
    let Some((tel1, sub, perm)) = instantiate_telescope(tc, &var_tel, (m - 1 - i) as usize, &p)? else {
        if retry {
            // `RetryNormalised`: "s <- lensVarTel normalise s;
            //  #8577: Need to normalise 'u' under 'varTel'".
            //
            // Weaker than upstream: `reduce::normalise` keeps the sort
            // annotations inside a `Pi` un-normalised, and the dependency
            // analysis of `instantiate_telescope` reads them, so a dependency
            // that only survives in a sort is still seen.  That
            // over-approximates the dependencies, i.e. refuses.
            let empty = crate::syntax_internal::Tele::empty();
            let vt = map_tele_types(tc, &empty, &s.var_tel, true)?;
            let u2 = tc.add_context_tele(&vt, |tc| crate::reduce::normalise(tc, u))?;
            let s2 = UState {
                var_tel: vt,
                ..s.clone()
            };
            return solution_step(tc, &s2, k, a, eq_info, i, u2, false);
        }
        // `Nothing -> return $! UnifyStuck [UnifyRecursiveEq (varTel s) a i u]`
        // (`Unify.hs:912-913`): the solution, after `normalise`, mentions the
        // variable it solves (through the types of the variables it mentions,
        // `varDependencies`).  Upstream's answer only when this port's
        // `None` is not an artefact of its weaker `normalise` (see above):
        // [`recursive_eq_certain`] re-derives the dependency from occurrences
        // outside sort annotations only, a subset of upstream's.
        let ut = pattern_to_term(tc, &p)?;
        if recursive_eq_certain(tc, &var_tel, i, ut) {
            // `UnifyRecursiveEq (varTel s) a i u`, `a` the solution's type
            // in `varTel s` (`isHom`), `u` as it was solved for.
            let rec = if crate::error_pretty::recording(tc) {
                let x = tc.st.terms.var(Tier::Scratch, i, &[]);
                crate::error_pretty::unif_failure_recursive(tc, &var_tel, a.term, x, u)
            } else {
                None
            };
            return Ok(StepOut::Stuck(StuckWhy::Upstream(Some(("UnifyRecursiveEq", rec)))));
        }
        return Ok(StepOut::Stuck(StuckWhy::Port("index unification: Solution, but the solution mentions the variable it solves")));
    };
    // `solveVar`'s new state: the equations move to the new telescope along
    // `sub` (dot patterns of a variable are that variable as terms, so `rho`
    // and `sub` agree there), and `flexVars` is `permuteFlex`ed.
    let eq_tel = sub.apply_tele(tc, &s.eq_tel)?;
    let mut eq_lhs = Vec::with_capacity(s.eq_lhs.len());
    for &x in &s.eq_lhs {
        eq_lhs.push(sub.apply_term(tc, x)?);
    }
    let mut eq_rhs = Vec::with_capacity(s.eq_rhs.len());
    for &x in &s.eq_rhs {
        eq_rhs.push(sub.apply_term(tc, x)?);
    }
    let s_mod = UState {
        var_tel: var_tel.clone(),
        ..s.clone()
    };
    let flex = propagate_flex(tc, &s_mod, &sub, tel1.len(), false)?;
    // `rho = sub `composeS` dotSub`.
    let rho = compose_pat_subst(tc, sub, dot_sub)?;
    let s1 = UState {
        var_tel: tel1,
        flex,
        eq_tel,
        eq_lhs,
        eq_rhs,
    };
    // `solveEq k (applyPatSubst rho u) s'`.  "Do not eagerly reduce" (#3578).
    let u1 = rho.apply_term(tc, u)?;
    let n_eqs = s1.eq_count();
    let proof = solve_eq_proof(tc, n_eqs, k, u1);
    let s2 = solve_eq(tc, k, u1, s1);
    // `tellUnifyProof sigma; tellUnifySolutionPerm perm`.
    Ok(StepOut::Unifies(s2, Some(rho), Some(SolutionOut { proof, perm })))
}

/// `inplaceS i (dotP (Var i []))`: the identity, except that variable `i` is
/// replaced by a dot pattern of itself.
///
/// ```haskell
/// inplaceS k u = singletonS k u `composeS` liftS (k + 1) (raiseS (-1))
/// ```
///
/// which is `[var 0 .. var (k-1)] ++ u :# raiseS (k+1)`.
fn inplace_dot(tc: &mut Tc<'_>, i: u32) -> PatSubst {
    let v = tc.st.terms.var(Tier::Scratch, i, &[]);
    let mut out = PatSubst::cons(Pattern::DotP(PatternInfoId(0), v), PatSubst::raise(i + 1));
    for j in (0..i).rev() {
        out = PatSubst::cons(var_pat(j), out);
    }
    out
}

/// `updModality md vars tel`:
///
/// ```haskell
/// updModality md vars tel
///   | IntMap.null vars = tel
///   | otherwise        = telFromList $ zipWith' upd (downFrom $ size tel) (telToList tel)
///   where upd i a | Just md' <- IntMap.lookup i vars = setModality (composeModality md md') a
///                 | otherwise                        = a
/// ```
fn update_modality(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    md: &agda_syntax::common::Modality,
    bound: &[(u32, agda_syntax::common::Modality)],
) -> Telescope {
    let n = tel.len();
    let mut out = tel.clone();
    for (j, e) in out.entries.iter_mut().enumerate() {
        let x = (n - 1 - j) as u32;
        let Some((_, md2)) = bound.iter().find(|(y, _)| *y == x) else {
            continue;
        };
        let mut d = *tc.st.terms.dom(e.dom);
        let mut info = tc.st.terms.arg_info(d.info).clone();
        info.modality = agda_syntax::common::compose_modality(md, md2);
        d.info = tc.st.terms.intern_arg_info(info);
        e.dom = tc.st.terms.alloc_dom(Tier::Scratch, d);
    }
    out
}

/// `patternBindingForcedVars forced v` (`Unify.hs:972`): turn `v` into a
/// pattern binding as many of the `forced` variables as possible, in
/// non-forced positions, and say which were bound and at what modality.
///
/// ```haskell
/// go md v = ifM (noForced v) (return $! dotP v) $ do
///   v' <- lift $ lift $ reduce v
///   case v' of
///     Var i [] -> bind md i  -- we know i is forced
///     Con c ci es
///       | Just vs <- allApplyElims es -> do
///         fs <- defForced <$> getConstInfo (conName c)
///         let goArg Forced    v = return $! fmap (unnamed . dotP) v
///             goArg NotForced v = fmap unnamed <$> traverse (go $ composeModality md $ getModality v) v
///         (ps, bound) <- listen $ zipWithM goArg (fs ++! repeat NotForced) vs
///         if IntMap.null bound
///           then return $! dotP v  -- bound nothing
///           else do
///             let cpi = (toConPatternInfo ci) { conPLazy = True }
///             return $! ConP c cpi $! map' (setOrigin Inserted) ps
///       | otherwise -> return $! dotP v
///     _ -> return $! dotP v
/// bind md i = gets (IntMap.lookup i) >>= \case
///   Just md' | related md POLE md' -> do
///     tell $! IntMap.singleton i md; modify $! IntMap.delete i
///     return $! varP (deBruijnVar i)
///   _ -> return $! dotP (Var i [])
/// ```
///
/// The recursion follows the solution's constructor nesting, which is the
/// normal form of an index, so it runs on an explicit stack: an `Eval` frame
/// decides one subterm, a `Build` frame assembles a constructor once its
/// arguments are decided.
fn pattern_binding_forced_vars(
    tc: &mut Tc<'_>,
    forced: &[(u32, agda_syntax::common::Modality)],
    v: TermId,
) -> TCM<(DeBruijnPattern, Vec<(u32, agda_syntax::common::Modality)>)> {
    use agda_syntax::common::{self as c, Modality};
    enum Frame {
        Eval { v: TermId, md: Modality },
        Build {
            con: crate::syntax_internal::ConHeadId,
            record: bool,
            infos: Vec<ArgInfo>,
            v: TermId,
            bound_before: usize,
        },
        Done(DeBruijnPattern),
    }
    // The state: forced variables not yet bound.
    let mut remaining: Vec<(u32, Modality)> = forced.to_vec();
    let mut bound: Vec<(u32, Modality)> = Vec::new();
    // Results, in left-to-right order, consumed by `Build`.
    let mut results: Vec<DeBruijnPattern> = Vec::new();
    let mut stack: Vec<Frame> = vec![Frame::Eval { v, md: c::unit_modality() }];
    while let Some(f) = stack.pop() {
        match f {
            Frame::Done(p) => results.push(p),
            Frame::Eval { v, md } => {
                // `noForced v`: no remaining forced variable is free in `v`.
                let no_forced = !remaining
                    .iter()
                    .any(|(x, _)| crate::free::free_in(&mut tc.st.terms, *x, &v));
                if no_forced {
                    results.push(Pattern::DotP(PatternInfoId(0), v));
                    continue;
                }
                let w = crate::reduce::reduce(tc, v)?;
                match tc.st.terms.view(w) {
                    Term::Var(i, _) if tc.st.terms.spine(w).is_empty() => {
                        // `bind md i`.
                        let pos = remaining.iter().position(|(x, md2)| {
                            *x == i && c::more_usable_modality(&md, md2)
                        });
                        match pos {
                            Some(p) => {
                                remaining.remove(p);
                                bound.push((i, md));
                                results.push(var_pat(i));
                            }
                            None => {
                                let t = tc.st.terms.var(Tier::Scratch, i, &[]);
                                results.push(Pattern::DotP(PatternInfoId(0), t));
                            }
                        }
                    }
                    Term::Con(con, ci, _) => {
                        let es: Vec<Elim> = tc.st.terms.spine(w).to_vec();
                        let Some(args) = crate::conversion::all_apply_elims(&es) else {
                            // "Higher constructor (es has IApply)".
                            results.push(Pattern::DotP(PatternInfoId(0), v));
                            continue;
                        };
                        let name = tc.st.terms.con_head(con).name;
                        let fs: Vec<IsForced> = match tc
                            .st
                            .def_id(name)
                            .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
                            .map(|d| d.the_def.clone())
                        {
                            Some(Defn::Constructor(cd)) => cd.forced.to_vec(),
                            _ => Vec::new(),
                        };
                        let infos: Vec<ArgInfo> = args
                            .iter()
                            .map(|(ai, _)| tc.st.terms.arg_info(*ai).clone())
                            .collect();
                        stack.push(Frame::Build {
                            con,
                            record: matches!(ci, c::ConOrigin::ConORec),
                            infos: infos.clone(),
                            v,
                            bound_before: bound.len(),
                        });
                        // `go md (DontCare v) = dotP`: an argument upstream
                        // would hold under `DontCare` (a `Prop`-typed one,
                        // see [`con_args_not_dont_care`]) binds nothing.
                        let keep = con_args_not_dont_care(tc, name)?.unwrap_or_default();
                        // Arguments right-to-left onto the stack, so they are
                        // decided (and pushed to `results`) left to right.
                        for (k, (_, a)) in args.iter().enumerate().rev() {
                            if matches!(fs.get(k), Some(IsForced::Forced))
                                || !keep.get(k).copied().unwrap_or(false)
                            {
                                stack.push(Frame::Done(Pattern::DotP(PatternInfoId(0), *a)));
                            } else {
                                let md2 = c::compose_modality(&md, &infos[k].modality);
                                stack.push(Frame::Eval { v: *a, md: md2 });
                            }
                        }
                    }
                    _ => results.push(Pattern::DotP(PatternInfoId(0), v)),
                }
            }
            Frame::Build {
                con,
                record,
                infos,
                v,
                bound_before,
            } => {
                let n = infos.len();
                let ps: Vec<DeBruijnPattern> = results.split_off(results.len() - n);
                if bound.len() == bound_before {
                    // "bound nothing".
                    results.push(Pattern::DotP(PatternInfoId(0), v));
                } else {
                    // `(toConPatternInfo ci) { conPLazy = True }`, "Not
                    // setting conPType"; arguments `setOrigin Inserted`.
                    let cpi = Box::new(ConPatternInfo {
                        info: PatternInfoId(0),
                        record,
                        fall_through: false,
                        ty: None,
                        lazy: true,
                        prio: 0,
                    });
                    let args: Vec<NamedArg<DeBruijnPattern>> = ps
                        .into_iter()
                        .zip(infos)
                        .map(|(p, mut ai)| {
                            ai.origin = c::Origin::Inserted;
                            agda_syntax::common::Arg::new(ai, unnamed(p))
                        })
                        .collect();
                    results.push(Pattern::ConP(con, cpi, args.into_boxed_slice()));
                }
            }
        }
    }
    let Some(p) = results.pop() else {
        return crate::monad::base::impossible();
    };
    Ok((p, bound))
}

/// `optWithoutK` and `eSplitOnStrict`, as the unifier reads them.
///
/// Upstream's `Rules/LHS/Unify.hs` consults `withoutKOption` in exactly two
/// places that decide what is *accepted*:
///
/// * `unifyStep`'s `Deletion` arm (`Unify.hs:533-547`): a reflexive equation
///   is deleted unless `withoutK && not splitOnStrict`, in which case it is
///   `UnifyStuck [UnifyReflexiveEq …]` — "Cannot eliminate reflexive equation
///   … because K has been disabled".
/// * its `Injectivity` arm (`Unify.hs:552`, used at 606): when the
///   higher-dimensional unification is stuck, "if not --without-K, we can
///   simply ignore the higher-dimensional equations".  That reads `withoutK`
///   **alone** — `splitOnStrict` does not enter into it.
///
/// `cubicalCompatibleOption` is read in one place that does *not* decide what
/// is accepted (`Unify.hs:255`, choosing between `buildLeftInverse` and a
/// recorded reason).  Under `--cubical-compatible --with-K` — legal, and
/// merely listed in `unsafePragmaOptions` (`Options/Base.hs:863`) — a
/// `Deletion` makes `buildLeftInverse` return `Illegal` (`LeftInverse.hs:66`)
/// and `Coverage.hs:1082` emits the *warning* `UnsupportedIndexedMatch`,
/// which is not an error warning.  So `--cubical-compatible` gates `Deletion`
/// only through the `--without-K` it implies, and only by default:
///
/// | flags | `optWithoutK` | `Deletion` |
/// |---|---|---|
/// | none | `False` | performed |
/// | `--without-K` | `True` | refused |
/// | `--cubical-compatible` / `--cubical[=…]` | `True` (`setDefault True`, `Base.hs:1208`, `:1220`) | refused |
/// | `--cubical-compatible --with-K`, either order | `False` (`withKFlag` writes a `Value`, which `setDefault` leaves alone) | performed |
///
/// The driver implements those implications (`agda_driver`'s
/// `cubical_compatible_flag`, `cubical_flag`, `with_k_flag`), so the collapsed
/// [`PragmaOptions::without_k`](crate::monad::options::PragmaOptions) is
/// already upstream's `optWithoutK`, and that is the only option read here.
///
/// # Deviation from the Haskell original
///
/// Upstream reads both inside `unifyStep`.  They cannot change during one
/// `unifyIndices` (`setPragmaOptions` runs between declarations, and
/// `eSplitOnStrict` is set by the caller around the whole call), so they are
/// read once in [`unify_indices`] and the step function is a pure function of
/// this value.  `eSplitOnStrict` is not an environment flag here but the
/// `split_on_strict` argument of [`unify_indices`], which both callers compute
/// from `isStrictDataSort` exactly where upstream's `withKIfStrict` does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KRule {
    /// `withoutKOption`.
    without_k: bool,
    /// `viewTC eSplitOnStrict`.
    split_on_strict: bool,
}

impl KRule {
    /// Read the two inputs.
    #[must_use]
    pub fn of(opts: crate::monad::options::PragmaOptions, split_on_strict: bool) -> KRule {
        KRule {
            without_k: opts.without_k_option(),
            split_on_strict,
        }
    }

    /// `Unify.hs:541`'s guard, negated: may a reflexive equation be deleted?
    #[must_use]
    pub fn deletion_allowed(self) -> bool {
        !(self.without_k && !self.split_on_strict)
    }

    /// Why `Deletion` was refused: upstream's `UnifyReflexiveEq`.
    ///
    /// With it refused,
    ///
    /// ```text
    /// K : {A : Set} (P : {x : A} → x ≡ x → Set) → (∀ x → P refl) → ∀ {x} (p : x ≡ x) → P p
    /// K P p refl = p _
    /// ```
    ///
    /// does not check under `--without-K` — which is what
    /// `~/agda/test/Fail/WithoutK1.agda` and `Issue865Big.agda` assert.
    ///
    /// Upstream's answer here is a *soft* `SplitError`, which `checkLHS`
    /// catches in order to try the next split, and which the unifier itself
    /// catches in order to try the next strategy and the next equation
    /// (`tryUnifyStep`'s fallback, `Unify.hs:964`).  This port's search does
    /// the same, but some of its strategies are approximations, so a stuck
    /// end is upstream's `UnifyStuck` only when [`incomplete_at`] finds no
    /// gap in any state visited; then it is [`UnifyResult::UnificationStuck`]
    /// and the LHS checker raises the soft `SplitError.UnificationStuck`.
    /// Otherwise it stays [`UnifyResult::Stuck`], a `NotImplemented`.
    #[must_use]
    pub fn why_deletion(self) -> &'static str {
        "index unification needs Deletion (the K rule), which --without-K forbids"
    }

    /// Why `Injectivity` was refused at an *indexed* data type.
    ///
    /// This is upstream's `UnifyIndicesNotVars` — "Cannot apply injectivity to
    /// the equation … because I cannot generalize over the indices …".
    #[must_use]
    pub fn why_injectivity(self) -> &'static str {
        if self.without_k {
            "index unification cannot apply injectivity at an indexed data type without \
             generalising over the indices, and --without-K forbids ignoring them"
        } else {
            "index unification cannot apply injectivity at an indexed data type: the \
             higher-dimensional unification of Unify.hs:590 is not ported"
        }
    }
}

/// `isStrictDataSort = maybe False ((IsStrict ==) . univFibrancy) . sortUniv`
/// (`Syntax/Internal.hs:1170`): is this (reduced) sort `SSet ℓ` or `SSetωᵢ`?
#[must_use]
pub fn is_strict_data_sort(tc: &mut Tc<'_>, s: crate::syntax_internal::SortId) -> bool {
    use crate::syntax_internal::{Sort, Univ};
    matches!(
        tc.st.terms.view_sort(s),
        Sort::Univ(Univ::USSet, _) | Sort::Inf(Univ::USSet, _)
    )
}

/// `replicate (size delta1) NotForced ++ cforced` (`Rules/LHS.hs:1458-1466`,
/// `Coverage.hs:1014-1017`): the forcedness of `Δ₁Γ` when splitting on the
/// constructor `c`, for [`unify_indices`].
///
/// "Variables in Δ₁ are not forced, since the unifier takes care to not
/// introduce forced variables."  `cforced` is `defForced <$> getConstInfo c`;
/// the `eMakeCase` arm (no forcing during interactive case splitting) is not
/// ported, because interactive case splitting is not.
#[must_use]
pub fn split_forced(tc: &Tc<'_>, c: crate::syntax_internal::ConHeadId, n_delta1: usize) -> Vec<IsForced> {
    let name = tc.st.terms.con_head(c).name;
    let mut out = vec![IsForced::NotForced; n_delta1];
    if let Some(Defn::Constructor(cd)) =
        tc.st.def_id(name).and_then(|i| tc.st.definition(i)).map(|d| &d.the_def)
    {
        out.extend(cd.forced.iter().copied());
    }
    out
}

/// How many `Pi`s [`is_eta_var`] will look under.  A type can unfold to `Pi`s
/// forever (`F n = Nat → F (suc n)`); upstream would loop there, this gives
/// up, which only declines a `Solution`.
const ETA_VAR_PI_LIMIT: u32 = 64;

/// `isEtaVar u a` (`Records.hs:968`), restricted to its variable and `Pi`
/// cases: is `u : a` beta-eta-equal to a variable, and which?
///
/// ```haskell
/// case (u, unEl a) of
///   (Var i' es', _)  -> do … areEtaVarElims (var i') b es' es; return i'
///   (_, Def d pars)  -> …  -- eta records: not ported
///   (_, Pi dom cod)  -> addContext dom $ do
///     let u' = raise 1 u `apply` [argFromDom dom $> var 0]
///     (-1 +) <$!> isEtaVarG u' (absBody cod) mi' (es ++ [Apply 0])
/// ```
///
/// So `λ {x} → f {x}` at `{x : A} → B x` is the variable `f`
/// (`Succeed/Issue259b`).  Two restrictions, both of which only decline:
/// the eta-record case is not ported, and in `areEtaVarElims` each argument
/// must reduce to the expected *bare* variable rather than to anything
/// eta-equal to it.  A head that is one of the variables bound on the way in
/// (`i' < n`, which upstream would turn into a negative index) is refused.
///
/// Runs in `varTel`; `a` is the equation's type there.
pub(crate) fn is_eta_var(tc: &mut Tc<'_>, u: TermId, a: Type) -> TCM<Option<u32>> {
    let mut ctx = crate::syntax_internal::Tele::empty();
    let mut u = u;
    let mut a = a;
    let mut n: u32 = 0;
    loop {
        let here = ctx.clone();
        let found = tc.add_context_tele(&here, |tc| {
            let bu = crate::reduce::whnf(tc, u)?.ignore();
            if let Term::Var(i, _) = tc.st.terms.view(bu) {
                let es: Vec<Elim> = tc.st.terms.spine(bu).to_vec();
                if es.len() != n as usize || i < n {
                    return Ok::<_, crate::monad::base::TCErr>(Err(None));
                }
                // `areEtaVarElims`: argument `k` must be variable `n-1-k`.
                for (k, e) in es.iter().enumerate() {
                    let Elim::Apply(_, w) = e else {
                        return Ok(Err(None));
                    };
                    let bw = crate::reduce::whnf(tc, *w)?.ignore();
                    let want = n - 1 - k as u32;
                    match tc.st.terms.view(bw) {
                        Term::Var(j, _) if j == want && tc.st.terms.spine(bw).is_empty() => {}
                        _ => return Ok(Err(None)),
                    }
                }
                return Ok(Err(Some(i - n)));
            }
            let ba = crate::reduce::whnf(tc, a.term)?.ignore();
            Ok(Ok(match tc.st.terms.view(ba) {
                Term::Pi(dom, cod) => Some((dom, cod)),
                _ => None,
            }))
        })?;
        let (dom, cod) = match found {
            Err(answer) => return Ok(answer),
            Ok(None) => return Ok(None),
            Ok(Some(p)) => p,
        };
        if n >= ETA_VAR_PI_LIMIT {
            return Ok(None);
        }
        // `u' = raise 1 u `apply` [argFromDom dom $> var 0]`, `a' = absBody cod`.
        let info = tc.st.terms.dom(dom).info;
        let u1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, u);
        let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
        u = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, u1, &[Elim::Apply(info, v0)]);
        a = crate::conversion::open_abs_type(tc, cod);
        ctx.extend(cod.name, dom);
        n += 1;
    }
}

/// `pureBlockOrEqualType`: compare two types **without** keeping anything the
/// comparison did.
///
/// This is not a convenience.  `equal_type` instantiates the metavariables it
/// meets, and upstream declines to do that here: `solutionStep` only wants to
/// know whether the variable's type already *is* the equation's type, and
/// solving a meta to make it so would commit the whole check to a choice the
/// unifier has no right to make.  Upstream gets this from `pureConversion`,
/// which restores the state with `putTC oldState`; here it is
/// [`crate::monad::state::TCState::rollback`], which undoes meta
/// instantiations, constraints, definitions and warnings alike.
///
/// `Err(blocker)` is upstream's `Left block`, `Ok(false)` its `Right False`
/// (a rigid mismatch, including a `TypeError`), `Ok(true)` its `Right True`.
///
/// `Ok(None)` is this port's [`Pure::WouldBlock`]: not upstream's answer, so
/// the caller refuses rather than reporting `Right False`.
fn pure_block_or_equal_type(tc: &mut Tc<'_>, a: Type, b: Type) -> TCM<Result<Option<bool>, Blocker>> {
    Ok(match pure_conversion(tc, |tc| crate::conversion::equal_type(tc, a, b))? {
        Pure::Equal => Ok(Some(true)),
        Pure::Unequal => Ok(Some(false)),
        Pure::Blocked(b) => Err(b),
        // Upstream would be blocked on the meta it was not allowed to solve.
        // Answering "not equal" instead only skips the `Solution` candidate —
        // every remaining strategy is sound on its own — so it is a refusal,
        // never a wrong step.  Answering "equal", as this did before the
        // journal was consulted, believed an equality whose witness the
        // rollback had just thrown away.
        Pure::WouldBlock => Ok(None),
    })
}

/// `pureBlockOrEqualTerm` (`Conversion/Pure.hs:64`).
pub(crate) fn pure_block_or_equal_term(tc: &mut Tc<'_>, a: Type, u: TermId, v: TermId) -> TCM<Pure> {
    pure_conversion(tc, |tc| crate::conversion::equal_term(tc, a, u, v))
}

/// What `pureConversion` (`Conversion/Pure.hs:21`) can answer.
pub(crate) enum Pure {
    /// `Right True`.
    Equal,
    /// `Right False`: a type error, or a block on `neverUnblock`.
    Unequal,
    /// `Left block`.
    Blocked(Blocker),
    /// The comparison succeeded, but only by changing the state — solving or
    /// creating a meta, or adding a constraint.  Upstream runs under
    /// `ePureConversion`, where each of those is a `patternViolation`
    /// (`MetaVars.hs:74,77`, `Constraints.hs:50`), so it would have been
    /// `Left block`; the meta it would block on is not recoverable from a
    /// rolled-back state, so this is its own answer and every caller refuses
    /// on it.
    WouldBlock,
}

/// `pureConversion rigidblock flexblock nonblocked m`, with the state always
/// restored.
///
/// # Deviation from the Haskell original
///
/// Upstream sets `eCompareBlocked` and `ePureConversion` and then restores
/// the whole `TCState` (`putTC oldState`); both flags are set here too
/// (`Conversion/Pure.hs:22`).  Under `ePureConversion` an assignment, a new
/// meta or a new constraint is a pattern violation on the meta concerned
/// (`MetaVars.hs:74-85`, `Constraints.hs:50-51`; ported at
/// `meta_vars::assign`, `assign_term`, `new_meta_with*` and
/// `constraints::add_constraint`), so a comparison that leans on one comes
/// back as [`Pure::Blocked`] with upstream's blocker, and the index
/// unifier's `Deletion` step answers `UnifyBlocked` as upstream's does
/// (`Unify.hs:536-537`).
///
/// A side effect that reaches the state by a path *without* such a guard is
/// still caught: [`TCState::changed_since`] turns a success that leaned on
/// it into [`Pure::WouldBlock`] rather than [`Pure::Equal`].
///
/// [`TCState::changed_since`]: crate::monad::state::TCState::changed_since
fn pure_conversion(tc: &mut Tc<'_>, m: impl FnOnce(&mut Tc<'_>) -> TCM<()>) -> TCM<Pure> {
    let mark = tc.st.undo_mark();
    let r = tc.scoped(
        |e| {
            e.flags.set_compare_blocked(true);
            e.flags.set_pure_conversion(true);
        },
        m,
    );
    let impure = tc.st.changed_since(&mark);
    tc.st.rollback(mark);
    Ok(match r {
        Ok(()) if impure => Pure::WouldBlock,
        Ok(()) => Pure::Equal,
        // `pureConversion`'s `rigidblock` arm.
        Err(crate::monad::base::TCErr::PatternErr(b)) if b.is_never() => Pure::Unequal,
        Err(crate::monad::base::TCErr::PatternErr(b)) => Pure::Blocked(b),
        // "András 2024-10-21: we treat this as a rigid blocker."
        Err(crate::monad::base::TCErr::TypeError(_)) => Pure::Unequal,
        Err(err) => return Err(err),
    })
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
        prio: 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monad::state::TCState;
    use crate::syntax_internal::{Dom, NamedNameId, Tele, TeleEntry, Univ};

    struct Fix {
        st: TCState,
        set0: crate::syntax_internal::SortId,
        ty: Type,
    }

    fn fix() -> Fix {
        let mut st = TCState::new();
        let l = st.terms.closed_level(Tier::Persistent, 0);
        let set0 = st.terms.univ_sort(Tier::Persistent, Univ::UType, l);
        let term = st.terms.sort_term(Tier::Persistent, set0);
        let ty = Type { sort: set0, term };
        Fix { st, set0, ty }
    }

    impl Fix {
        fn dom(&mut self, value: TermId) -> crate::syntax_internal::DomId {
            let info = self
                .st
                .terms
                .intern_arg_info(agda_syntax::common::default_arg_info());
            let d = Dom {
                info,
                name: NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(self.set0),
                value,
            };
            self.st.terms.alloc_dom(Tier::Persistent, d)
        }
        fn tele(&mut self, doms: &[TermId]) -> Telescope {
            Tele {
                entries: doms
                    .iter()
                    .enumerate()
                    .map(|(j, &u)| TeleEntry {
                        name: agda_utils::Symbol::from_index(j as u32),
                        dom: self.dom(u),
                    })
                    .collect(),
            }
        }
    }

    /// The index a pattern substitution sends `i` to, when it sends it to a
    /// variable at all.
    fn var_at(tc: &mut Tc<'_>, rho: &PatSubst, i: u32) -> u32 {
        match lookup_pat(tc, rho, i).expect("in range") {
            Pattern::VarP(_, x) => x.index,
            p => panic!("expected a variable, got {p:?}"),
        }
    }

    /// `singletonS n u` leaves `0..n-1` alone, replaces `n`, and strengthens.
    #[test]
    fn singleton_replaces_exactly_one_index() {
        let mut f = fix();
        let mut tc = Tc::new(&mut f.st);
        let p = Pattern::LitP(
            PatternInfoId(0),
            tc.st
                .terms
                .intern_literal(agda_syntax::literal::Literal::LitNat(7u32.into())),
        );
        let rho = PatSubst::singleton(2, p);
        assert_eq!(var_at(&mut tc, &rho, 0), 0);
        assert_eq!(var_at(&mut tc, &rho, 1), 1);
        assert!(matches!(
            lookup_pat(&mut tc, &rho, 2).unwrap(),
            Pattern::LitP(..)
        ));
        // Index 3 is the first variable *after* the one that was replaced, so
        // it drops to 2: `singletonS` shortens the context by one.
        assert_eq!(var_at(&mut tc, &rho, 3), 2);
        assert_eq!(var_at(&mut tc, &rho, 4), 3);
    }

    /// `dropS n rho` is `rho` with its first `n` entries consumed:
    /// `lookupS (dropS n rho) i == lookupS rho (i + n)`.
    ///
    /// Checked across every constructor, because `dropS`'s `Lift` and
    /// `Strengthen` arms are the two that are easy to get off by one and
    /// neither has a visible symptom.
    #[test]
    fn drop_agrees_with_lookup_shifted() {
        let mut f = fix();
        let mut tc = Tc::new(&mut f.st);
        let lit = |tc: &mut Tc<'_>, k: u32| {
            Pattern::LitP(
                PatternInfoId(0),
                tc.st
                    .terms
                    .intern_literal(agda_syntax::literal::Literal::LitNat(k.into())),
            )
        };
        let l0 = lit(&mut tc, 0);
        let l1 = lit(&mut tc, 1);
        let candidates: Vec<PatSubst> = vec![
            PatSubst::Id,
            PatSubst::raise(3),
            PatSubst::cons(l0.clone(), PatSubst::cons(l1.clone(), PatSubst::raise(2))),
            PatSubst::lift(2, PatSubst::cons(l0.clone(), PatSubst::Id)),
            PatSubst::strengthen(2, PatSubst::cons(l1.clone(), PatSubst::raise(1))),
            PatSubst::wk(1, PatSubst::lift(3, PatSubst::cons(l0, PatSubst::raise(1)))),
        ];
        for rho in &candidates {
            for n in 0..4u32 {
                let dropped = PatSubst::drop(n, rho.clone()).expect("no EmptyS here");
                for i in 0..4u32 {
                    let a = lookup_pat(&mut tc, &dropped, i);
                    let b = lookup_pat(&mut tc, rho, i + n);
                    match (a, b) {
                        (Ok(a), Ok(b)) => assert_eq!(
                            format!("{a:?}"),
                            format!("{b:?}"),
                            "dropS {n} at {i} on {rho:?}"
                        ),
                        // Both must be `__IMPOSSIBLE__` or neither.
                        (Err(_), Err(_)) => {}
                        (a, b) => panic!("dropS {n} at {i} on {rho:?}: {a:?} vs {b:?}"),
                    }
                }
            }
        }
    }

    /// `applySubst (rho `composeS` sgm) == applySubst rho . applySubst sgm`.
    #[test]
    fn compose_is_composition() {
        let mut f = fix();
        let mut tc = Tc::new(&mut f.st);
        let l0 = Pattern::LitP(
            PatternInfoId(0),
            tc.st
                .terms
                .intern_literal(agda_syntax::literal::Literal::LitNat(0u32.into())),
        );
        let candidates: Vec<PatSubst> = vec![
            PatSubst::Id,
            PatSubst::raise(2),
            PatSubst::cons(l0.clone(), PatSubst::raise(1)),
            PatSubst::lift(1, PatSubst::cons(l0.clone(), PatSubst::Id)),
            PatSubst::strengthen(1, PatSubst::Id),
            PatSubst::singleton(1, l0),
        ];
        for rho in &candidates {
            for sgm in &candidates {
                // Some pairs are `__IMPOSSIBLE__` upstream too — `composeS`
                // looks up variable 0 of `rho` under a `Lift`, and `rho` may
                // have strengthened it away.  Those are ill-typed
                // compositions, not disagreements.
                let Ok(c) = compose_pat_subst(&mut tc, rho.clone(), sgm.clone()) else {
                    continue;
                };
                for i in 0..4u32 {
                    let direct = lookup_pat(&mut tc, &c, i);
                    let stepwise = lookup_pat(&mut tc, sgm, i)
                        .and_then(|p| apply_pat_subst_pattern(&mut tc, rho, p));
                    match (direct, stepwise) {
                        (Ok(a), Ok(b)) => assert_eq!(
                            format!("{a:?}"),
                            format!("{b:?}"),
                            "compose {rho:?} after {sgm:?} at {i}"
                        ),
                        (Err(_), Err(_)) => {}
                        (a, b) => panic!("compose {rho:?} after {sgm:?} at {i}: {a:?} vs {b:?}"),
                    }
                }
            }
        }
    }

    /// `instantiateTelescope` has to *reorder*, not just delete.
    ///
    /// Γ = `(a : Set) (b : a) (c : Set)`, and `a` (index 2) is solved with `c`
    /// (index 0), which is bound to its right.  `b` mentions `a`, so it has to
    /// move after `c`; deleting `a` in place would leave `b : c` with `c` not
    /// yet in scope.  The answer is Γ' = `(c : Set) (b : c)`.
    #[test]
    fn instantiate_telescope_moves_dependents_past_the_solution() {
        let mut f = fix();
        let s = f.ty.term;
        let v0 = f.st.terms.var(Tier::Persistent, 0, &[]);
        let tel = f.tele(&[s, v0, s]);
        let mut tc = Tc::new(&mut f.st);

        let c = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let p = Pattern::DotP(PatternInfoId(0), c);
        // `a` is index 2 of 3, i.e. de Bruijn *level* 0.
        let (tel1, sigma, _) = instantiate_telescope(&mut tc, &tel, 0, &p)
            .expect("no error")
            .expect("no cycle");

        assert_eq!(tel1.len(), 2);
        // The names say the order: entry 2 (`c`) then entry 1 (`b`).
        assert_eq!(tel1.entries[0].name, agda_utils::Symbol::from_index(2));
        assert_eq!(tel1.entries[1].name, agda_utils::Symbol::from_index(1));
        // And `b`'s type is now `c`, which is variable 0 from where `b` sits.
        let bty = tc.st.terms.dom(tel1.entries[1].dom).value;
        assert!(
            matches!(tc.st.terms.view(bty), Term::Var(0, _)),
            "b's type should be `c`, i.e. var 0"
        );
        // Γ' ⊢ sigma : Γ.  `c` (0) stays `c` (now 1), `b` (1) stays `b` (0),
        // and `a` (2) becomes `c` (1).
        assert_eq!(var_at(&mut tc, &sigma, 0), 1);
        assert_eq!(var_at(&mut tc, &sigma, 1), 0);
        match lookup_pat(&mut tc, &sigma, 2).unwrap() {
            Pattern::DotP(_, u) => {
                assert!(matches!(tc.st.terms.view(u), Term::Var(1, _)), "a := c");
            }
            p => panic!("expected a dot pattern for the solved variable, got {p:?}"),
        }
    }

    /// The cycle case: `a := suc a` cannot be solved, and must come back as
    /// `None` rather than as a telescope that mentions a variable it dropped.
    #[test]
    fn instantiate_telescope_refuses_a_cycle() {
        let mut f = fix();
        let s = f.ty.term;
        let tel = f.tele(&[s, s]);
        let mut tc = Tc::new(&mut f.st);
        // Solve variable 1 (level 0) with a term mentioning variable 1.
        let u = tc.st.terms.var(Tier::Scratch, 1, &[]);
        let p = Pattern::DotP(PatternInfoId(0), u);
        assert!(instantiate_telescope(&mut tc, &tel, 0, &p)
            .expect("no error")
            .is_none());
    }
}
