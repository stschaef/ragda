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

/// The "no refinement needed" fragment: walk the index telescope, demanding
/// that each pair is already convertible.
fn unify_equal_indices(
    tc: &mut Tc<'_>,
    gamma: &Telescope,
    a: Type,
    us: &[TermId],
    vs: &[TermId],
) -> TCM<UnifyResult> {
    let mut ty = a;
    for k in 0..us.len() {
        let b = crate::reduce::whnf(tc, ty.term)?;
        let head = b.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
            return Ok(UnifyResult::Stuck("index telescope is not a function type"));
        };
        let dt = crate::rules::term::dom_type(tc, dom);
        let (u, v) = (us[k], vs[k]);
        match crate::rules::lhs::try_soft(tc, |tc| crate::conversion::equal_term(tc, dt, u, v)) {
            Ok(()) => {}
            Err(crate::monad::base::TCErr::PatternErr(bl)) => {
                return Ok(UnifyResult::Blocked(bl))
            }
            Err(crate::monad::base::TCErr::TypeError(_)) => {
                // Upstream's `Conflict`/`Cycle` steps decide this properly.  We
                // decide only the case we can decide *soundly*: two distinct
                // constructors of a `data` type can never be equal.
                return if constructor_conflict(tc, dt, u, v)? {
                    Ok(UnifyResult::NoUnify)
                } else {
                    Ok(UnifyResult::Stuck(
                        "index unification needs a solution or injectivity step",
                    ))
                };
            }
            Err(e) => return Err(e),
        }
        // The remaining index types depend on this one; instantiate with `u`,
        // which by the check above is convertible with `v`.
        ty = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, u);
    }
    Ok(UnifyResult::Unifies {
        tel: gamma.clone(),
        sigma: PatSubst::Id,
    })
}

/// Are `u` and `v` headed by *different* constructors of a `data` type?
///
/// This is the only refutation this port performs, and it is the only one that
/// is unconditionally sound without the rest of the unifier: canonicity gives
/// that `c us` and `c' vs` with `c /= c'` are never convertible, *provided* the
/// type is a `data` type (a record type with eta has exactly one constructor,
/// so the question does not arise, but a record *without* eta could in
/// principle be given more later, and we refuse rather than assume).
fn constructor_conflict(tc: &mut Tc<'_>, ty: Type, u: TermId, v: TermId) -> TCM<bool> {
    let bu = crate::reduce::whnf(tc, u)?;
    if !bu.blocker().is_never() {
        return Ok(false);
    }
    let bv = crate::reduce::whnf(tc, v)?;
    if !bv.blocker().is_never() {
        return Ok(false);
    }
    let (Term::Con(c1, _, _), Term::Con(c2, _, _)) =
        (tc.st.terms.term(bu.ignore()), tc.st.terms.term(bv.ignore()))
    else {
        return Ok(false);
    };
    if c1 == c2 {
        return Ok(false);
    }
    // The type must be a `data` type, applied or not.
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
