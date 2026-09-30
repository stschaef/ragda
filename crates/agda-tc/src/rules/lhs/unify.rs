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
//! refuting or refining the telescope, or backtracks.  [`unify_step`] is that
//! function, with upstream's `completeStrategyAt` ordering; the table in its
//! documentation says which strategies are here and which fall through.
//!
//! Four are implemented:
//!
//! * **`Solution`** — `x =?= u` with `x` flexible.  This is what `refl`, and
//!   every indexed family, needs.  It removes `x` from the telescope with
//!   [`instantiate_telescope`] and records the refinement in the returned
//!   [`PatSubst`], so a solved index becomes a dot pattern.  `--without-K` does
//!   *not* gate it; what `--without-K` forbids is `Deletion`, and the line that
//!   keeps the two apart is `basicUnifyStrategy`'s `i == j -> mzero` (see
//!   [`solution_step`]) — without it, `K` would be derivable.
//! * **`Injectivity`** — `c us =?= c vs` decomposing into the arguments.  The
//!   decomposed equations carry their types only at a *non-indexed* data type;
//!   see [`con_arg_types`] for why, and for why that still covers
//!   `Vec A (suc n)`.
//! * **`Conflict`** — two different constructors of a `data` type:
//!   [`UnifyResult::NoUnify`], which the caller turns into upstream's hard
//!   `ImpossibleConstructor`.  This is what makes
//!   `f : Vec A zero -> _ ; f (x :: xs) = _` a *rejection* rather than a
//!   mystery.
//! * **`Deletion`** — definitional equality, refused under both [`KRule`]
//!   policies while [`K_RULE_PORTED`] is off.
//!
//! Anything else is [`UnifyResult::Stuck`], and the caller turns that into a
//! `NotImplemented`.  **This is deliberate and it is the sound direction**: a
//! refinement we cannot compute is a split we refuse, never a split we perform
//! with the wrong substitution.  Still missing:
//!
//! * `Cycle` and `LitConflict`, both *refutations*: declining them only rejects
//!   more, never accepts more.
//! * `EtaExpandVar`, `EtaExpandEquation`, `TypeConInjectivity`,
//!   `InjectivePragma`, `StripSizeSuc`, `SkipIrrelevantEquation`.
//! * `isEtaVar` beyond a bare `Var i []`, and `patternBindingForcedVars`
//!   beyond `dotP` (the forcing analysis is unported; [`has_forced_arguments`]
//!   is the guard that keeps that assumption honest).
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

    /// Is this the identity?  Lets the callers skip whole traversals, which is
    /// the point §1.8 makes about rebuilding every node on every path.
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
            // ```haskell
            // IApplyP i t u x ->
            //   case useName (dbPatVarName x) $ lookupS rho $ dbPatVarIndex x of
            //     IApplyP _ _ _ y -> IApplyP i (applyPatSubst rho t) (applyPatSubst rho u) y
            //     VarP  _ y       -> IApplyP i (applyPatSubst rho t) (applyPatSubst rho u) y
            //     _ -> __IMPOSSIBLE__
            // ```
            //
            // The variable of an `IApplyP` must stay a variable; anything else
            // is upstream's `__IMPOSSIBLE__`, refused here rather than
            // panicked on.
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
        // `patternToElim`: an `IApplyP` nested under a constructor is an
        // `IApply`, as at the top level.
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
pub fn instantiate_telescope(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    k: usize,
    p: &DeBruijnPattern,
) -> TCM<Option<(Telescope, PatSubst)>> {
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
    let fvs: BTreeSet<u32> = crate::free::free_var_map(&tc.st.terms, &u)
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
    Ok(Some((tel1, sigma)))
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
    // `initUnifyState`, in `gamma`.
    let eqs = match tc.add_context_tele(&gamma.clone(), |tc| init_equations(tc, a, us, vs))? {
        Ok(eqs) => eqs,
        Err(stuck) => return Ok(stuck),
    };
    let mut st = UState {
        var_tel: gamma.clone(),
        eqs,
        sigma: PatSubst::Id,
    };
    unify_loop(tc, &mut st)
}

/// Is the K rule *implemented* here, for the day someone asks for it?
///
/// No.  It is a named constant rather than a deleted branch because the two
/// halves of the K rule have to arrive together, and this file is where that
/// was learned the expensive way:
///
/// * `checkEqualityStrategy` → `Deletion` is the half everybody thinks of, and
///   it *is* written below — the `equal_term` call in [`unify_step`]'s last
///   arm.  It has always been unreachable.
/// * `Injectivity`'s **higher-dimensional** half is the other, and it is not
///   written at all.  Upstream (`Unify.hs:604`) may "ignore the
///   higher-dimensional equations and simplify the equation as in the
///   non-indexed case" only `unless withoutK`.
///
/// Turning this on without porting the hdu would hand `--with-K` files a
/// *half* K rule.  Leaving the hdu fallback in while believing `Deletion` was
/// the only gate is how `test/Fail/WithoutK5.agda`'s `weak-K` came to check
/// clean here; see [`KRule::Injectivity`](KRule) below.
const K_RULE_PORTED: bool = false;

/// `optWithoutK` and `optCubicalCompatible`, as the unifier reads them.
///
/// Upstream's `Rules/LHS/Unify.hs` consults `withoutKOption` in exactly two
/// places that decide what is *accepted* — `unifyStep`'s `Deletion` arm
/// (`Unify.hs:536`) and its `Injectivity` arm (`Unify.hs:552`, used at 604) —
/// and `cubicalCompatibleOption` in one that does not (`Unify.hs:252`,
/// choosing between `buildLeftInverse` and a recorded reason; the left-inverse
/// machinery of `Unify/LeftInverse.hs` is unported in its entirety, and a
/// missing left inverse is a term that does not compute, never a term that is
/// wrongly accepted).
///
/// # Deviation from the Haskell original
///
/// This used to be `pub const WITHOUT_K: bool = true` — an *assumption* that
/// the restrictive setting is always in force, on the grounds that it can only
/// over-reject.  The assumption was sound; believing it had been discharged
/// was not.  A constant is not greppable as a *consumer* of
/// [`PragmaOptions::without_k`](crate::monad::options::PragmaOptions), so the
/// question "does the unifier apply every restriction the flag names?" never
/// got asked, and the answer was no.
///
/// So the option is read, and the two arms that differ are named. Both still
/// refuse, because [`K_RULE_PORTED`] is off: the difference is which *reason*
/// the user is told, and — the point — that `grep without_k_option` now finds
/// this file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KRule {
    /// `--without-K`, or `--cubical-compatible` / `--cubical`, which imply it
    /// (`impliedPragmaOptions`). The steps below are forbidden by the
    /// *language*, and `agda` rejects the same programs.
    Disabled,
    /// The user did not ask for `--without-K`. The steps below are still
    /// refused, because this build has not ported them; `agda` accepts
    /// programs this rejects, which is the documented over-rejection at
    /// `agda-cli`'s `--with-K` entry.
    Unimplemented,
}

impl KRule {
    /// `withoutKOption` ∨ `cubicalCompatibleOption`, the disjunction
    /// `TerminationPolicy::of` already reads for the same reason.
    #[must_use]
    pub fn of(opts: crate::monad::options::PragmaOptions) -> KRule {
        if opts.without_k_option() || opts.cubical_compatible_option() {
            KRule::Disabled
        } else {
            KRule::Unimplemented
        }
    }

    /// Why `Deletion` was refused.
    ///
    /// With it refused,
    ///
    /// ```text
    /// K : {A : Set} (P : {x : A} → x ≡ x → Set) → (∀ x → P refl) → ∀ {x} (p : x ≡ x) → P p
    /// K P p refl = p _
    /// ```
    ///
    /// does not check — which is what `~/agda/test/Fail/WithoutK1.agda` and
    /// `Issue865Big.agda` assert.
    #[must_use]
    pub fn why_deletion(self) -> &'static str {
        match self {
            KRule::Disabled => {
                "index unification needs Deletion (the K rule), which --without-K forbids"
            }
            KRule::Unimplemented => {
                "index unification needs Deletion (the K rule), which this build does not perform"
            }
        }
    }

    /// Why `Injectivity` was refused at an *indexed* data type.
    ///
    /// This is upstream's `UnifyIndicesNotVars` — "Cannot apply injectivity to
    /// the equation … because I cannot generalize over the indices …".
    #[must_use]
    pub fn why_injectivity(self) -> &'static str {
        match self {
            KRule::Disabled => {
                "index unification cannot apply injectivity at an indexed data type without \
                 generalising over the indices, and --without-K forbids ignoring them"
            }
            KRule::Unimplemented => {
                "index unification cannot apply injectivity at an indexed data type: the \
                 higher-dimensional unification of Unify.hs:590 is not ported"
            }
        }
    }
}

/// One equation still to be decided.
///
/// `ty` is the type the two sides inhabit, when it is known, and `info` the
/// `domInfo` of the index-telescope entry it came from — together they are
/// upstream's `Dom Type` at position `k` of `eqTel`.  `ty` is `Some` for the
/// equations `unifyIndices` was handed and `None` for those produced by
/// `Injectivity`, which would need the constructor's argument telescope
/// instantiated at the arguments already consumed.  Both `Solution` and
/// `Deletion` read it, so an equation with no type is never *solved*, only
/// decomposed or refuted.
#[derive(Clone)]
struct Eqn {
    ty: Option<Type>,
    /// `domInfo` of the equation's entry in the index telescope.
    info: ArgInfo,
    lhs: TermId,
    rhs: TermId,
}

/// `UnifyState`, minus the fields this port does not need.
///
/// # Deviation from the Haskell original
///
/// * `flexVars` is gone.  Both call sites — `Rules/LHS.hs:1469` and
///   `Coverage.hs:1018`, each with the comment "All variables are flexible" —
///   pass `allFlexVars`, i.e. *every* variable of the telescope, so
///   `findFlexible` always succeeds and `solveVar`'s `permuteFlex` of
///   "everything" is "everything".  `allFlexVars` also gives every variable
///   `ImplicitFlex`, which fixes `chooseFlex` at `ChooseEither`; see
///   [`solution_step`].  The `IsForced` component is read only by
///   `patternBindingForcedVars`, which is the identity here — again see
///   [`solution_step`], which carries the guard that keeps it so.
/// * `eqTel`/`eqLHS`/`eqRHS` are one flat `Vec<Eqn>` rather than a telescope
///   plus two spines, because the equation types are instantiated as they are
///   read off the index telescope (see [`init_equations`]) instead of living in
///   a telescope that `solveEq` substitutes into.  Upstream's `isHom` guard —
///   "the equation's type must not mention the other equation variables" — is
///   then vacuous rather than a reason to skip a step: an [`Eqn`]'s type always
///   lives in `var_tel` already.
struct UState {
    /// `varTel`, i.e. `Γ`.
    var_tel: Telescope,
    /// The equations still to be decided, innermost-last so that `pop` walks
    /// them left to right.  Every component lives in [`UState::var_tel`].
    eqs: Vec<Eqn>,
    /// `Γ ⊢ sigma : Γ₀`: the refinement accumulated so far.
    sigma: PatSubst,
}

/// What one `unifyStep` did.
enum Step {
    /// The equation held with no refinement: drop it.
    Done,
    /// `Injectivity`: replace the equation by these, in order.
    Push(Vec<Eqn>),
    /// `Solution`: the refined telescope and `Γ' ⊢ rho : Γ`.
    Solved(Telescope, PatSubst),
    /// `Conflict`.
    NoUnify,
    Blocked(Blocker),
    Stuck(&'static str),
}

/// `initUnifyState`: read the equation types off the index telescope.
///
/// # Deviation from the Haskell original
///
/// Upstream keeps `eqTel` as a telescope and lets `solveEq` substitute each
/// solved value into the later entries.  Here entry `k`'s type is instantiated
/// eagerly at `us[k]` — the *constructor's* index, which is upstream's `eqLHS`.
/// Once the equations hold that is the same type definitionally, because the
/// accumulated `sigma` is applied to every surviving equation and
/// `sigma us[k] ≡ sigma vs[k]` is exactly what solving equation `k` establishes;
/// and if an equation does not hold we return `NoUnify` or `Stuck` and the
/// instantiation is discarded.  What it buys is that an equation's type never
/// mentions an equation *variable*, so upstream's `isHom` guard is vacuous here
/// rather than a reason to skip `Solution` and retry at another position.
fn init_equations(
    tc: &mut Tc<'_>,
    a: Type,
    us: &[TermId],
    vs: &[TermId],
) -> TCM<Result<Vec<Eqn>, UnifyResult>> {
    let mut work: Vec<Eqn> = Vec::with_capacity(us.len());
    let mut ty = a;
    for k in 0..us.len() {
        let b = crate::reduce::whnf(tc, ty.term)?;
        let head = b.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
            return Ok(Err(UnifyResult::Stuck(
                "index telescope is not a function type",
            )));
        };
        let dt = crate::rules::term::dom_type(tc, dom);
        let info = tc.st.terms.arg_info(tc.st.terms.dom(dom).info).clone();
        work.push(Eqn {
            ty: Some(dt),
            info,
            lhs: us[k],
            rhs: vs[k],
        });
        ty = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, us[k]);
    }
    // Innermost-last, so that `pop` walks them left to right.
    work.reverse();
    Ok(Ok(work))
}

/// `unify`: apply steps until `isUnifyStateSolved`.
///
/// The worklist is explicit for two reasons.  `Injectivity` recurses into
/// constructor arguments, whose depth follows the *normal form* of the index
/// and not the source text, which §6.1 says must not go on the Rust stack; and
/// `Solution` rewrites the whole state, so the loop has to be able to come back
/// round with a different telescope.
///
/// # Deviation from the Haskell original
///
/// Upstream's `rightToLeftStrategy` offers the equations from the right; this
/// walks them left to right.  Either produces a most general unifier — variable
/// elimination is confluent up to renaming — and the order upstream needs is a
/// consequence of `isHom`, which does not apply here (see [`init_equations`]).
fn unify_loop(tc: &mut Tc<'_>, st: &mut UState) -> TCM<UnifyResult> {
    // `withoutKOption` / `cubicalCompatibleOption`, read once.  Upstream reads
    // them inside `unifyStep`; they cannot change during a single
    // `unifyIndices` (`setPragmaOptions` runs between declarations), and
    // reading them here keeps the step function a pure function of the policy.
    let k_rule = KRule::of(tc.st.pragma_options());

    // A fuel counter: `Injectivity` on a cyclic term cannot happen (terms are
    // well-founded) but a bug here would hang the checker rather than fail it.
    let mut fuel: u32 = 1_000_000;

    while let Some(e) = st.eqs.pop() {
        fuel = fuel.saturating_sub(1);
        if fuel == 0 {
            return Ok(UnifyResult::Stuck("index unification did not terminate"));
        }
        // Every step runs in the *current* telescope, which `Solution` shortens
        // and reorders; reducing in the original one would read the wrong types
        // off the context.
        let tel = st.var_tel.clone();
        let step = tc.add_context_tele(&tel, |tc| unify_step(tc, k_rule, &tel, &e))?;
        match step {
            Step::Done => {}
            Step::Push(es) => {
                for e in es.into_iter().rev() {
                    st.eqs.push(e);
                }
            }
            Step::Solved(tel, rho) => {
                st.var_tel = tel;
                // `solveVar`: the remaining equations move to the new telescope.
                let old = std::mem::take(&mut st.eqs);
                let mut new = Vec::with_capacity(old.len());
                for e in old {
                    let ty = match e.ty {
                        Some(t) => Some(rho.apply_type(tc, t)?),
                        None => None,
                    };
                    let lhs = rho.apply_term(tc, e.lhs)?;
                    let rhs = rho.apply_term(tc, e.rhs)?;
                    new.push(Eqn {
                        ty,
                        info: e.info,
                        lhs,
                        rhs,
                    });
                }
                st.eqs = new;
                // `tellUnifySubst rho`: `Γ'' ⊢ rho ∘ sigma : Γ₀`.
                let old_sigma = std::mem::replace(&mut st.sigma, PatSubst::Id);
                st.sigma = compose_pat_subst(tc, rho, old_sigma)?;
            }
            Step::NoUnify => return Ok(UnifyResult::NoUnify),
            Step::Blocked(b) => return Ok(UnifyResult::Blocked(b)),
            Step::Stuck(why) => return Ok(UnifyResult::Stuck(why)),
        }
    }
    Ok(UnifyResult::Unifies {
        tel: st.var_tel.clone(),
        sigma: std::mem::replace(&mut st.sigma, PatSubst::Id),
    })
}

/// One `unifyStep`, in upstream's `completeStrategyAt` order.
///
/// | upstream strategy | here |
/// |---|---|
/// | `skipIrrelevantStrategy` | not ported: falls through |
/// | `basicUnifyStrategy` → `Solution` | [`solution_step`] |
/// | `literalStrategy` | equal literals discharge the equation; a clash is `Stuck`, because `LitConflict` needs the literal's `BUILTIN` data type and that table is unported |
/// | `dataStrategy` → `Injectivity` | same constructor both sides: decompose, **only** at a *non-indexed* data type, where upstream's higher-dimensional unification is the identity.  At an indexed one the hdu is what licenses the step and it is unported, so the step is `Stuck` — see [`con_arg_types`] |
/// | `dataStrategy` → `Conflict` | different constructors of a `data` type: `NoUnify` |
/// | `dataStrategy` → `Cycle` | not ported: falls through.  It is a *refutation*, so declining it only rejects more |
/// | `etaExpandVarStrategy`, `etaExpandEquationStrategy`, `injectiveTypeConStrategy`, `injectivePragmaStrategy`, `simplifySizesStrategy` | not ported: fall through |
/// | `checkEqualityStrategy` → `Deletion` | definitional equality — refused under both [`KRule`] policies while [`K_RULE_PORTED`] is off |
///
/// As upstream's `msum`/`tryUnifyStep` does, a strategy whose side conditions
/// fail hands over to the next rather than ending the search; only the last
/// one's failure is reported.
fn unify_step(tc: &mut Tc<'_>, k_rule: KRule, var_tel: &Telescope, e: &Eqn) -> TCM<Step> {
    let bl = crate::reduce::whnf(tc, e.lhs)?;
    if !bl.blocker().is_never() {
        return Ok(Step::Blocked(bl.blocker()));
    }
    let br = crate::reduce::whnf(tc, e.rhs)?;
    if !br.blocker().is_never() {
        return Ok(Step::Blocked(br.blocker()));
    }
    let (lu, rv) = (bl.ignore(), br.ignore());

    // `basicUnifyStrategy`, which upstream tries before `dataStrategy`.
    if let Some(s) = solution_step(tc, var_tel, e, lu, rv)? {
        return Ok(s);
    }

    Ok(match (tc.st.terms.term(lu), tc.st.terms.term(rv)) {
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
                return Ok(Step::Stuck(
                    "a constructor applied to a projection in an index",
                ));
            };
            if x1.len() != x2.len() {
                // Different arities at the same constructor: the spines
                // are not both fully applied, which `getFullyAppliedConType`
                // would have to sort out.
                return Ok(Step::Stuck(
                    "the same constructor at two different arities in an index",
                ));
            }
            // The decomposed equations' types, read off the constructor's own
            // argument telescope.  Without them `Solution` cannot fire on a
            // decomposed equation, which is the whole of `Vec A (suc n)`.
            //
            // `None` is **not** a licence to decompose untyped.  It is
            // upstream's higher-dimensional unification failing, and
            // `Unify.hs:604` may fall back to "ignore the higher-dimensional
            // equations and simplify as in the non-indexed case" only
            // `unless withoutK`.  Decomposing anyway is that fallback, i.e.
            // the K rule, and it is what let `test/Fail/WithoutK5.agda`'s
            //
            //     weak-K : {A : Set} {a b : A} (p q : a ≡ b) (α β : p ≡ q) → α ≡ β
            //     weak-K refl .refl refl refl = refl
            //
            // check clean here: `refl =?= refl` at the *indexed* type `a ≡ a`
            // decomposed into zero equations and discharged itself.  See
            // [`con_arg_types`] for which `None`s are which; every one of them
            // is "the indices were not generalised over", so every one of them
            // is refused.
            let Some(tys) = con_arg_types(tc, e.ty, c1, &x1)? else {
                return Ok(Step::Stuck(k_rule.why_injectivity()));
            };
            let mut out = Vec::with_capacity(x1.len());
            for k in 0..x1.len() {
                out.push(Eqn {
                    ty: Some(tys[k].0),
                    info: tys[k].1.clone(),
                    lhs: x1[k].1,
                    rhs: x2[k].1,
                });
            }
            Step::Push(out)
        }
        // `Conflict`: two *different* constructors of a `data` type can
        // never be equal.  This is the only refutation the port performs,
        // and it is what makes `f (x ∷ xs)` at `Vec A zero` a rejection
        // rather than a mystery.
        (Term::Con(c1, _, _), Term::Con(c2, _, _)) => {
            let _ = (c1, c2);
            if in_data_type(tc, e)? {
                Step::NoUnify
            } else {
                Step::Stuck("a constructor clash at a type that is not a `data` type")
            }
        }
        (Term::Lit(l1), Term::Lit(l2)) => {
            if l1 == l2 {
                Step::Done
            } else {
                // Upstream's `LitConflict` needs the literal's type to be a
                // `data` type with a `BUILTIN`; the table is unported.
                Step::Stuck("a literal clash in an index")
            }
        }
        // Everything else is `Deletion` or a step that refines.
        _ => {
            // `unifyStep`'s `Deletion` arm, `Unify.hs:533-547`.  Upstream
            // refuses a *reflexive* equation under `--without-K`; this refuses
            // the step outright, under both policies, because
            // [`K_RULE_PORTED`] is off — see that constant for why the two
            // halves of the K rule may not be enabled separately.
            if !K_RULE_PORTED || k_rule == KRule::Disabled {
                return Ok(Step::Stuck(k_rule.why_deletion()));
            }
            let Some(t) = e.ty else {
                return Ok(Step::Stuck(
                    "index unification needs Deletion at a type this port did not track",
                ));
            };
            match crate::rules::lhs::try_soft(tc, |tc| crate::conversion::equal_term(tc, t, lu, rv))
            {
                Ok(()) => Step::Done,
                Err(crate::monad::base::TCErr::PatternErr(b)) => Step::Blocked(b),
                Err(crate::monad::base::TCErr::TypeError(_)) => {
                    Step::Stuck("index unification needs a solution or injectivity step")
                }
                Err(err) => return Err(err),
            }
        }
    })
}

/// The types of a constructor's arguments at a given fully applied type.
///
/// Upstream's `Injectivity` step reaches the same thing the long way round: it
/// calls `getFullyAppliedConType`, takes a `telView` of the result, and splices
/// the resulting `ctel` into `eqTel`, so the decomposed equations inhabit the
/// constructor's argument telescope.  Here the equations are flat, so the
/// telescope is instantiated as it is read — at the *left-hand* arguments,
/// which is the same reasoning [`init_equations`] documents.
///
/// # Why only a non-indexed data type
///
/// Upstream's `Injectivity` does not simply decompose.  It first runs a
/// *higher-dimensional* unification — `unifyIndices'` again, generalising the
/// given indices `ixs` to the constructor's target indices `cixs` in the
/// telescope `eqTel1 ++ ctel` — and only `unless withoutK` may it fall back to
/// "ignore the higher-dimensional equations and simplify as in the non-indexed
/// case".  The hdu is not ported, so that fallback is the only way an indexed
/// family could be decomposed here — and it is precisely the K rule.
///
/// When the data type has **no indices**, `cixs` is empty and the hdu is
/// upstream's `([], []) -> Unifies (tel, idS, [])` — it succeeds immediately
/// with the identity, and what is left is exactly this decomposition.  So the
/// non-indexed case is upstream's behaviour verbatim, and the indexed case is
/// refused.
///
/// This is not a small restriction in practice: the decompositions that matter
/// are on the *index's own* type, not on the family.  `Vec A (suc n)` gives
/// `suc n' =?= suc n` at `N`, and `N` has no indices.
///
/// # `None` means refuse, not "decompose untyped"
///
/// Every `None` below is a way of failing to generalise over the indices, so
/// every one of them is upstream's `UnifyIndicesNotVars` and the caller turns
/// it into [`Step::Stuck`]:
///
/// * the equation has no recorded type, or its head is not a `data`
///   application, or the constructor is not in the signature yet, or `whnf`
///   blocked, or the spine outran the telescope — in none of these do we know
///   the family is index-free, and upstream's `dataStrategy` would not have
///   proposed `Injectivity` at all;
/// * the family **has** indices, which is the hdu case above.
///
/// The caller used to push untyped equations instead, on the grounds that an
/// untyped equation "can be decomposed but never *solved* or *refuted*".  That
/// is true and it is not enough: an equation between two nullary applications
/// of the same constructor decomposes into *nothing*, which discharges it.
/// `refl =?= refl` at `a ≡ a` is exactly that, and it is the K rule.
fn con_arg_types(
    tc: &mut Tc<'_>,
    ety: Option<Type>,
    c: crate::syntax_internal::ConHeadId,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<Option<Vec<(Type, ArgInfo)>>> {
    let Some(ety) = ety else {
        return Ok(None);
    };
    // The hdu gate: see above.
    match crate::rules::lhs::is_data_type(tc, ety)? {
        Some((_, _, ixs)) if ixs.is_empty() => {}
        _ => return Ok(None),
    }
    let Some((_, _, cty)) = crate::rules::lhs::fully_applied_con_type(tc, c, ety)? else {
        return Ok(None);
    };
    let mut out = Vec::with_capacity(args.len());
    let mut ty = cty;
    for arg in args {
        let b = crate::reduce::whnf(tc, ty.term)?;
        if !b.blocker().is_never() {
            return Ok(None);
        }
        let Term::Pi(dom, cod) = tc.st.terms.term(b.ignore()) else {
            return Ok(None);
        };
        let dt = crate::rules::term::dom_type(tc, dom);
        let info = tc.st.terms.arg_info(tc.st.terms.dom(dom).info).clone();
        out.push((dt, info));
        ty = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, arg.1);
    }
    Ok(Some(out))
}

/* -------------------------------------------------------------------------- */
/* Solution                                                                   */
/* -------------------------------------------------------------------------- */

/// `basicUnifyStrategy` followed by `solutionStep`.
///
/// `Some` means a step was taken (or the unifier is blocked); `None` means the
/// strategy does not apply, and [`unify_step`] goes on to the next one, exactly
/// as upstream's `msum` does.
///
/// # Which side is solved
///
/// `allFlexVars` gives every variable `ImplicitFlex`, so `chooseFlex` is always
/// `chooseFlex ImplicitFlex ImplicitFlex = ChooseEither`, and `ChooseEither`
/// selects upstream's `firstTryRight`: solve the variable on the *right* with
/// the term on the left, falling back to the mirror image.  Since `unifyIndices`
/// is called with the constructor's indices on the left and the given ones on
/// the right, that is what makes `f a b refl = …` bind `b := a` rather than the
/// other way round.
///
/// # What this port does not do
///
/// * `isEtaVar` is restricted to a bare `Var i []`.  Upstream additionally
///   accepts anything eta-equal to a variable — a record value of projections of
///   one variable, or a lambda whose body is one.  Refusing those is a refusal
///   to split, never a wrong split.
/// * `patternBindingForcedVars` is the identity.  It is `dotP u` exactly when
///   the forced-variable map is empty, and it is empty here because the port's
///   forcing analysis is unported: `ConstructorData::forced` is uniformly
///   `NotForced` (`rules/data.rs`, "Forcing").  `Rules/LHS.hs` builds the flex
///   list from `replicate (size delta1) NotForced ++ cforced`, so this holds as
///   long as `cforced` is trivial — which [`crate::rules::lhs`] and
///   [`crate::coverage::split`] check before calling in, rather than trusting.
/// * `RetryNormalised`: on a cycle upstream normalises `varTel` and `u` and
///   tries once more.  Here a cycle is `Stuck` at once.  `free(whnf t) ⊆
///   free(t)`, so skipping the normalisation can only *over*-approximate the
///   dependencies, i.e. find a cycle that is not there and refuse.
fn solution_step(
    tc: &mut Tc<'_>,
    var_tel: &Telescope,
    e: &Eqn,
    lu: TermId,
    rv: TermId,
) -> TCM<Option<Step>> {
    // Without the equation's type there is nothing to check `equalTypes`
    // against, and `Solution` is exactly the step that needs it.
    let Some(a) = e.ty else {
        return Ok(None);
    };
    let mi = as_var(tc, lu);
    let mj = as_var(tc, rv);
    let candidates: [Option<(u32, TermId)>; 2] = match (mi, mj) {
        // "Taken care of by checkEqualityStrategy": `x =?= x` is `Deletion`,
        // and under `--without-K` that is precisely the K rule.  Solving it
        // here would let `K P p refl = p _` through.
        (Some(i), Some(j)) if i == j => return Ok(None),
        (Some(i), Some(j)) => [Some((j, lu)), Some((i, rv))],
        (Some(i), None) => [Some((i, rv)), None],
        (None, Some(j)) => [Some((j, lu)), None],
        (None, None) => return Ok(None),
    };
    for cand in candidates.into_iter().flatten() {
        if let Some(s) = try_solution(tc, var_tel, e, a, cand.0, cand.1)? {
            return Ok(Some(s));
        }
    }
    Ok(None)
}

/// `solutionStep` for one choice of flexible variable.
fn try_solution(
    tc: &mut Tc<'_>,
    var_tel: &Telescope,
    e: &Eqn,
    a: Type,
    i: u32,
    u: TermId,
) -> TCM<Option<Step>> {
    use agda_syntax::common as c;
    let m = var_tel.len() as u32;
    if i >= m {
        // A variable from outside the unification telescope is not flexible.
        return Ok(None);
    }
    // `getVarType (m-1-i) s`: the *flattened* entry, so it lives in all of Γ.
    let Some(dom_i) = crate::telescope::var_type(&mut tc.st.terms, Tier::Scratch, var_tel, i)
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
    match pure_block_or_equal_type(tc, a, a2)? {
        Err(b) => return Ok(Some(Step::Blocked(b))),
        Ok(false) => return Ok(None),
        Ok(true) => {}
    }

    // The modality the solution has to be usable at (#2640).  Upstream:
    //
    //   mod = applyUnless (shapeIrrelevant `moreRelevant` eqrel) (setRelevance eqrel)
    //       $ applyUnless (usableQuantity envmod) (setQuantity zeroQuantity)
    //       $ varmod
    let eqmod = &e.info.modality;
    let envmod = tc.env.cold.modality.clone();
    let mut md = varmod.clone();
    if !c::usable_quantity(&envmod) {
        c::set_quantity_mod(c::zero_quantity(), &mut md);
    }
    if !c::more_relevant(&c::shape_irrelevant(), &eqmod.relevance) {
        c::set_relevance_mod(eqmod.relevance.clone(), &mut md);
    }
    if !crate::rules::data::usable_mod(tc, &md, u)? {
        // `UnifyUnusableModality`.
        return Ok(None);
    }
    // "We need a Flat equality to solve a Flat variable."
    if !c::more_cohesion(eqmod.cohesion, varmod.cohesion) {
        return Ok(None);
    }

    // `solveVar (m-1-i) p s`, with `p = patternBindingForcedVars ∅ u = dotP u`.
    let p = Pattern::DotP(PatternInfoId(0), u);
    let Some((tel, rho)) = instantiate_telescope(tc, var_tel, (m - 1 - i) as usize, &p)? else {
        // `UnifyRecursiveEq`: the solution mentions the variable it solves.
        return Ok(None);
    };
    Ok(Some(Step::Solved(tel, rho)))
}

/// Does this constructor have any *forced* arguments?
///
/// [`solution_step`] takes `patternBindingForcedVars ∅ u = dotP u`, which holds
/// exactly while the forced-variable map is empty — that is, while the port's
/// forcing analysis is unported and every `ConstructorData::forced` entry is
/// `NotForced` (`rules/data.rs`, "Forcing").  A caller about to hand
/// [`unify_indices`] a constructor with forced arguments must refuse instead:
/// upstream moves those variables' binding sites into the *pattern*, and
/// solving them where they stand would bind a variable twice in the pattern
/// substitution.  This is checked rather than assumed because getting it wrong
/// is silent.
pub fn has_forced_arguments(tc: &Tc<'_>, c: crate::syntax_internal::ConHeadId) -> bool {
    let name = tc.st.terms.con_head(c).name;
    let Some(def) = tc.st.def_id(name).and_then(|i| tc.st.definition(i)) else {
        return false;
    };
    match &def.the_def {
        Defn::Constructor(cd) => cd
            .forced
            .iter()
            .any(|f| matches!(f, crate::monad::state::IsForced::Forced)),
        _ => false,
    }
}

/// `isEtaVar`, restricted to a bare `Var i []`.
fn as_var(tc: &Tc<'_>, u: TermId) -> Option<u32> {
    match tc.st.terms.term(u) {
        Term::Var(i, _) if tc.st.terms.spine(u).is_empty() => Some(i),
        _ => None,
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
fn pure_block_or_equal_type(tc: &mut Tc<'_>, a: Type, b: Type) -> TCM<Result<bool, Blocker>> {
    let mark = tc.st.undo_mark();
    let r = crate::conversion::equal_type(tc, a, b);
    tc.st.rollback(mark);
    Ok(match r {
        Ok(()) => Ok(true),
        // `pureConversion`'s `rigidblock` arm.
        Err(crate::monad::base::TCErr::PatternErr(b)) if b.is_never() => Ok(false),
        Err(crate::monad::base::TCErr::PatternErr(b)) => Err(b),
        Err(crate::monad::base::TCErr::TypeError(_)) => Ok(false),
        Err(err) => return Err(err),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monad::state::TCState;
    use crate::syntax_internal::{Dom, NamedNameId, Tele, TeleEntry, Terms, Univ};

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
        let (tel1, sigma) = instantiate_telescope(&mut tc, &tel, 0, &p)
            .expect("no error")
            .expect("no cycle");

        assert_eq!(tel1.len(), 2);
        // The names say the order: entry 2 (`c`) then entry 1 (`b`).
        assert_eq!(tel1.entries[0].name, agda_utils::Symbol::from_index(2));
        assert_eq!(tel1.entries[1].name, agda_utils::Symbol::from_index(1));
        // And `b`'s type is now `c`, which is variable 0 from where `b` sits.
        let bty = tc.st.terms.dom(tel1.entries[1].dom).value;
        assert!(
            matches!(tc.st.terms.term(bty), Term::Var(0, _)),
            "b's type should be `c`, i.e. var 0"
        );
        // Γ' ⊢ sigma : Γ.  `c` (0) stays `c` (now 1), `b` (1) stays `b` (0),
        // and `a` (2) becomes `c` (1).
        assert_eq!(var_at(&mut tc, &sigma, 0), 1);
        assert_eq!(var_at(&mut tc, &sigma, 1), 0);
        match lookup_pat(&mut tc, &sigma, 2).unwrap() {
            Pattern::DotP(_, u) => {
                assert!(matches!(tc.st.terms.term(u), Term::Var(1, _)), "a := c");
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
