//! `Agda.TypeChecking.Patterns.Match`, and the clause-by-clause reduction
//! built on it (`appDefE''`, `TypeChecking/Reduce.hs:1002`).
//!
//! ```haskell
//! data Match a = Yes Simplification (IntMap (Arg a))
//!              | No MatchPrio
//!              | DontKnow MatchPrio OnlyLazy (Blocked ())
//! ```
//!
//! A definition reduces through its compiled clauses once it has them.
//! While its clauses are still being checked it has none, and upstream then
//! reduces by matching the clauses added so far one at a time
//! (`appDefE_`'s `Nothing` arm).  That is what this module is for: the
//! reducer calls [`app_def_clauses`] for a `Function` with clauses and no
//! case tree (`rules::def`'s `publish_clauses_so_far` makes that state).
//!
//! # Match priorities (issue #8559)
//!
//! "When combining `No` and `DontKnow`, the lower priority wins!"  Each
//! constructor pattern carries the [`MatchPrio`] of the split that made it
//! (`ConPatternInfo::prio`), and matching does not stop at the first
//! mismatch: a stuck match on a pattern the left-hand-side checker split
//! *earlier* beats a mismatch on one it split later, because the case tree
//! will split in that order too and be stuck there.  `test/Fail/Issue2964` is
//! the witness: a left-to-right reading takes the mismatch, moves on to the
//! catch-all and makes an equation hold that `agda` rejects.
//!
//! # Deviations from the Haskell original
//!
//! * `Yes`'s payload is a list of `(de Bruijn index, value)` rather than an
//!   `IntMap`; [`app_def_clauses`] builds the substitution from it the way
//!   `buildSubstitution` does.
//! * Literal priorities.  Upstream gives a split literal the default
//!   priority 0 (`litP`); this port does the same for every literal except a
//!   natural number.  Upstream never splits on a `Nat` literal at all
//!   (`expandLitPattern` turns it into a `suc`/`zero` tower whose
//!   constructors carry real priorities), and this port does, so there is no
//!   priority to give it that agrees with upstream's tower.  It gets the
//!   *highest* priority instead, so that its mismatch never beats a stuck
//!   match: the direction in which reduction is stuck more often than
//!   upstream's, never less.  For the same reason a `Nat` literal pattern
//!   against a constructor-headed value is `DontKnow`.
//! * `conPRecord`.  Upstream takes the eta-record arm for a constructor
//!   pattern whose `conPRecord` is set, which `splitCon` sets for exactly the
//!   record constructors; this port's split leaves the flag unset, so the arm
//!   is decided from the constructor itself (`eta_record_fields`).
//! * Matching recurses on the pattern, with a depth counter, as before.

use crate::monad::base::{TCErr, TCM};
use crate::monad::Tc;
use crate::reduce::whnf;
use crate::syntax_internal::{
    Blocked, Blocker, DBPatVar, DeBruijnPattern, Elim, MatchPrio, NotBlocked, Pattern, QNameId,
    Term, TermId, Tier,
};
use agda_syntax::common::named_arg;
use agda_syntax::literal::Literal;
use smallvec::SmallVec;

/// `Simplification`: did anything actually reduce?
///
/// A `Monoid` with `NoSimplification` as unit, as upstream.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Simplification {
    #[default]
    NoSimplification,
    YesSimplification,
}

impl Simplification {
    pub fn join(self, other: Simplification) -> Simplification {
        if self == Simplification::YesSimplification || other == Simplification::YesSimplification {
            Simplification::YesSimplification
        } else {
            Simplification::NoSimplification
        }
    }
}

/// `OnlyLazy`: "whether the inconclusive matches are only on lazy patterns".
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OnlyLazy {
    OnlyLazy,
    NonLazy,
}

impl OnlyLazy {
    fn join(self, other: OnlyLazy) -> OnlyLazy {
        if self == OnlyLazy::NonLazy || other == OnlyLazy::NonLazy {
            OnlyLazy::NonLazy
        } else {
            OnlyLazy::OnlyLazy
        }
    }
}

/// `Match Term`.
#[derive(Clone, Debug)]
pub enum Match {
    /// Matches, with the value of each pattern variable by its de Bruijn
    /// index.
    Yes(Simplification, Vec<(u32, TermId)>),
    /// "Mismatch where the constructor/literal pattern has the given priority."
    No(MatchPrio),
    /// "Stuck where the constructor/literal pattern has the given priority."
    DontKnow(MatchPrio, OnlyLazy, Blocked<()>),
}

impl Match {
    /// `mempty`.
    #[must_use]
    pub fn empty() -> Match {
        Match::Yes(Simplification::NoSimplification, Vec::new())
    }

    /// The `Semigroup` instance (`Patterns/Match.hs:78`).
    ///
    /// ```haskell
    /// (DontKnow p l b , DontKnow p' l' b' ) -> DontKnow (p <> p') (l <> l') (b <> b')
    /// (DontKnow{}     , Yes{}             ) -> m
    /// (DontKnow p _ _ , No p'             ) -> if p < p' then m else m'
    /// (Yes{}          , DontKnow{}        ) -> m'
    /// (No p           , DontKnow p' _ _   ) -> if p' < p then m' else m
    /// (No p           , No p'             ) -> No (p <> p')
    /// (No{}           , Yes{}             ) -> m
    /// (Yes{}          , No{}              ) -> m'
    /// (Yes s us       , Yes s' vs         ) -> Yes (s <> s') (us <> vs)
    /// ```
    pub fn and_then(self, other: Match) -> Match {
        match (self, other) {
            (Match::DontKnow(p, l, b), Match::DontKnow(q, l2, c)) => {
                Match::DontKnow(p.min(q), l.join(l2), b.combine(c, |_, _| ()))
            }
            (m @ Match::DontKnow(..), Match::Yes(..)) => m,
            (m @ Match::DontKnow(p, ..), m2 @ Match::No(q)) => {
                if p < q {
                    m
                } else {
                    m2
                }
            }
            (Match::Yes(..), m2 @ Match::DontKnow(..)) => m2,
            (m @ Match::No(p), m2 @ Match::DontKnow(q, ..)) => {
                if q < p {
                    m2
                } else {
                    m
                }
            }
            (Match::No(p), Match::No(q)) => Match::No(p.min(q)),
            (m @ Match::No(_), Match::Yes(..)) => m,
            (Match::Yes(..), m2 @ Match::No(_)) => m2,
            (Match::Yes(s1, mut v1), Match::Yes(s2, v2)) => {
                v1.extend(v2);
                Match::Yes(s1.join(s2), v1)
            }
        }
    }

    pub fn is_yes(&self) -> bool {
        matches!(self, Match::Yes(..))
    }
}

/// `matchCopatterns`/`matchPatterns`: match a clause's patterns against a
/// spine of the same length, through `foldMatch` (`Patterns/Match.hs:131`).
///
/// Returns the result together with the (possibly further reduced) spine, so
/// the caller never has to reduce an argument twice.  A spine shorter than
/// the patterns is `DontKnow … Underapplied`; [`app_def_clauses`] skips such
/// a clause before it gets here, as `appDefE''` does.
pub fn match_patterns(
    tc: &mut Tc<'_>,
    ps: &[agda_syntax::common::NamedArg<DeBruijnPattern>],
    es: &[Elim],
) -> TCM<(Match, SmallVec<[Elim; 6]>)> {
    let mut out: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(es);
    if ps.len() > es.len() {
        return Ok((
            Match::DontKnow(0, OnlyLazy::NonLazy, Blocked::NotBlocked(NotBlocked::Underapplied, ())),
            out,
        ));
    }
    let pats: Vec<&DeBruijnPattern> = ps.iter().map(named_arg).collect();
    let m = fold_match(tc, &pats, &mut out, 0)?;
    Ok((m, out))
}

/// `foldMatch`.
///
/// ```haskell
/// (p : ps, v : vs) -> do
///   (r, v') <- match p v
///   case r of
///     No prio | Just{} <- isProjP p -> return (No prio, v' : vs)
///     No _ -> do  -- Issue 2964: continue, the split order may not be left-to-right
///       (r', _vs') <- loop ps vs
///       return (r <> r', v' : vs)
///     DontKnow _ OnlyLazy _ -> do
///       (r', _vs') <- loop ps vs
///       return (r <> r', v' : vs)
///     DontKnow prio NonLazy m -> return (DontKnow prio NonLazy m, v' : vs)
///     Yes{} -> do
///       (r', vs') <- loop ps vs
///       return (r <> r', v' : vs')
/// ```
///
/// The `_vs'` that upstream discards after a `No` or a lazy `DontKnow`
/// ("Issue 2968: do not use vs' here") are discarded here too: the later
/// arguments are matched against a scratch copy.
fn fold_match(
    tc: &mut Tc<'_>,
    ps: &[&DeBruijnPattern],
    spine: &mut SmallVec<[Elim; 6]>,
    depth: u32,
) -> TCM<Match> {
    let mut result = Match::empty();
    // Once a `No` or a lazy `DontKnow` has been seen, the reduced forms of the
    // remaining arguments are not written back.
    let mut keep = true;
    let mut scratch: SmallVec<[Elim; 6]> = SmallVec::new();
    for (i, p) in ps.iter().enumerate() {
        let r = if keep {
            match_one(tc, p, spine, i, depth)?
        } else {
            match_one(tc, p, &mut scratch, i, depth)?
        };
        match r {
            Match::No(prio) if matches!(p, Pattern::ProjP(..)) => {
                return Ok(result.and_then(Match::No(prio)));
            }
            Match::DontKnow(prio, OnlyLazy::NonLazy, b) => {
                return Ok(result.and_then(Match::DontKnow(prio, OnlyLazy::NonLazy, b)));
            }
            r @ (Match::No(_) | Match::DontKnow(_, OnlyLazy::OnlyLazy, _)) => {
                if keep {
                    keep = false;
                    scratch = spine.clone();
                }
                result = result.and_then(r);
            }
            r @ Match::Yes(..) => result = result.and_then(r),
        }
    }
    Ok(result)
}

/// The priority a literal pattern matches with; see the module note.
fn lit_prio(l: &Literal) -> MatchPrio {
    match l {
        Literal::LitNat(_) => MatchPrio::MAX,
        _ => 0,
    }
}

/// `matchCopattern`/`matchPattern`: one pattern against spine slot `at`.
///
/// Recursive on the pattern's depth, which is user-sized: the stack grows on
/// demand (`agda_utils::stack`), and upstream has no limit either.
fn match_one(
    tc: &mut Tc<'_>,
    p: &DeBruijnPattern,
    spine: &mut SmallVec<[Elim; 6]>,
    at: usize,
    depth: u32,
) -> TCM<Match> {
    agda_utils::stack::ensure_sufficient_stack(|| match_one_go(tc, p, spine, at, depth))
}

fn match_one_go(
    tc: &mut Tc<'_>,
    p: &DeBruijnPattern,
    spine: &mut SmallVec<[Elim; 6]>,
    at: usize,
    depth: u32,
) -> TCM<Match> {
    let yes = |s: Simplification| Match::Yes(s, Vec::new());
    // `matchCopattern pat@ProjP{} elim@(Proj _ q)`: the projections compared
    // through `getOriginalProjection`; `matchCopattern ProjP{} Apply{} = No`
    // and `matchCopattern _ Proj{} = No` ("not impossible, see #2964").
    match (p, spine[at]) {
        (Pattern::ProjP(_, f), Elim::Proj(_, g)) => {
            let same = original_projection(tc, *f) == original_projection(tc, g);
            return Ok(if same { yes(Simplification::YesSimplification) } else { Match::No(0) });
        }
        (Pattern::ProjP(..), _) | (_, Elim::Proj(..)) => return Ok(Match::No(0)),
        _ => {}
    }
    // `matchCopattern p (Apply v) = matchPattern p v`, and an `IApply`
    // elimination is matched on its argument.
    let Some(v) = spine[at].is_apply() else {
        return crate::monad::base::impossible();
    };
    match p {
        Pattern::VarP(_, DBPatVar { index, .. }) | Pattern::IApplyP(_, _, _, DBPatVar { index, .. }) => {
            Ok(Match::Yes(Simplification::NoSimplification, vec![(*index, v)]))
        }
        Pattern::DotP(..) => Ok(yes(Simplification::NoSimplification)),

        Pattern::LitP(_, l) => {
            let lit = tc.st.terms.literal(*l).into_owned();
            let prio = lit_prio(&lit);
            let b = whnf(tc, v)?;
            let w = *b.value();
            store(spine, at, w);
            match (&b, tc.st.terms.view(w)) {
                (Blocked::NotBlocked(..), Term::Lit(l2)) => {
                    if *tc.st.terms.literal(l2) == lit {
                        Ok(yes(Simplification::YesSimplification))
                    } else {
                        Ok(Match::No(prio))
                    }
                }
                _ => Ok(Match::DontKnow(prio, OnlyLazy::NonLazy, stuck(&b, spine[at]))),
            }
        }

        Pattern::ConP(c, ci, args) => {
            let prio = ci.prio;
            let lazy = if ci.lazy { OnlyLazy::OnlyLazy } else { OnlyLazy::NonLazy };
            let cname = tc.st.terms.con_head(*c).name;
            // The eta-record arm: "necessary if we want to use the clauses
            // before record pattern translation (e.g., in type-checking
            // definitions by copatterns)".
            if let Some(fields) = eta_record_fields(tc, cname) {
                if let Term::Con(c2, _, _) = tc.st.terms.view(v) {
                    // Issue #7266: an application of a *different* constructor.
                    if tc.st.terms.con_head(c2).name != cname {
                        return Ok(Match::No(prio));
                    }
                }
                if fields.len() != args.len() {
                    return crate::monad::base::impossible();
                }
                let info = match spine[at] {
                    Elim::Apply(i, _) => i,
                    _ => tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info()),
                };
                let mut sub: SmallVec<[Elim; 6]> = SmallVec::with_capacity(fields.len());
                for f in &fields {
                    let pf = Elim::Proj(agda_syntax::common::ProjOrigin::ProjSystem, *f);
                    let u = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v, &[pf]);
                    sub.push(Elim::Apply(info, u));
                }
                let pats: Vec<&DeBruijnPattern> = args.iter().map(named_arg).collect();
                return fold_match(tc, &pats, &mut sub, depth + 1);
            }
            // `fallback`: `w <- traverse constructorForm =<< reduceB' v`.
            let b = whnf(tc, v)?;
            let w0 = *b.value();
            let w = crate::monad::builtin::constructor_form(tc, w0);
            store(spine, at, w0);
            match (&b, tc.st.terms.view(w)) {
                (Blocked::NotBlocked(..), Term::Con(c2, _, _)) => {
                    if tc.st.terms.con_head(c2).name != cname {
                        return Ok(Match::No(prio));
                    }
                    let mut sub: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(tc.st.terms.spine(w));
                    if sub.len() < args.len() {
                        return Ok(Match::DontKnow(
                            prio,
                            lazy,
                            Blocked::NotBlocked(NotBlocked::Underapplied, ()),
                        ));
                    }
                    // The constructor may carry erased parameters in front
                    // of its own arguments; the pattern list is authoritative.
                    let skip = sub.len() - args.len();
                    let mut rest: SmallVec<[Elim; 6]> = sub.drain(skip..).collect();
                    let pats: Vec<&DeBruijnPattern> = args.iter().map(named_arg).collect();
                    let r = fold_match(tc, &pats, &mut rest, depth + 1)?;
                    Ok(match r {
                        Match::Yes(_, vs) => Match::Yes(Simplification::YesSimplification, vs),
                        r => r,
                    })
                }
                // `Lit`, or anything else not a constructor: upstream's
                // `NotBlocked r _ -> DontKnow prio lazy (NotBlocked (stuckOn …))`
                // and `Blocked b _ -> DontKnow prio lazy (Blocked b ())`.
                _ => Ok(Match::DontKnow(prio, lazy, stuck(&b, spine[at]))),
            }
        }

        // `DefP` (higher inductive types): `fallback' f empty NonLazy ps v`
        // with a matcher for the `primHComp` application.  Not ported; stuck.
        Pattern::DefP(..) => Ok(Match::DontKnow(
            0,
            OnlyLazy::NonLazy,
            Blocked::NotBlocked(NotBlocked::StuckOn(spine[at]), ()),
        )),

        Pattern::ProjP(..) => crate::monad::base::impossible(),
    }
}

/// `getOriginalProjection`.
fn original_projection(tc: &Tc<'_>, f: QNameId) -> QNameId {
    let orig = tc.st.def_id(f).and_then(|i| tc.st.definition(i)).and_then(|d| match &d.the_def {
        crate::monad::state::Defn::Function(fd) => fd.projection.as_ref().and_then(|p| p.orig),
        _ => None,
    });
    orig.unwrap_or(f)
}

/// `isEtaRecordConstructor c`: the fields of `c`'s record, if `c` is the
/// constructor of a record with eta-equality.
fn eta_record_fields(tc: &Tc<'_>, c: QNameId) -> Option<Vec<QNameId>> {
    use crate::monad::state::{Defn, EtaEquality};
    let def = tc.st.def_id(c).and_then(|i| tc.st.definition(i))?;
    let Defn::Constructor(cd) = &def.the_def else {
        return None;
    };
    let rdef = tc.st.def_id(cd.data_name).and_then(|i| tc.st.definition(i))?;
    let Defn::Record(rd) = &rdef.the_def else {
        return None;
    };
    if !matches!(
        rd.eta_equality,
        EtaEquality::Specified(true) | EtaEquality::Inferred(true)
    ) {
        return None;
    }
    Some(rd.fields.iter().map(|f| f.thing).collect())
}

/// Write the reduced argument back: `MaybeReduced`, which is not an
/// optimisation but *required for correctness*.
fn store(spine: &mut SmallVec<[Elim; 6]>, at: usize, w: TermId) {
    spine[at] = match spine[at] {
        Elim::Apply(i, _) => Elim::Apply(i, w),
        Elim::IApply(x, y, _) => Elim::IApply(x, y, w),
        e @ Elim::Proj(..) => e,
    };
}

/// `stuckOn` for a blocked argument: a meta keeps its blocker, anything else
/// becomes `StuckOn` the elimination that failed to reduce.
fn stuck(b: &Blocked<TermId>, e: Elim) -> Blocked<()> {
    match b {
        Blocked::Blocked(x, _) => Blocked::Blocked(x.clone(), ()),
        Blocked::NotBlocked(w, _) => Blocked::NotBlocked(w.clone().stuck_on(e), ()),
    }
}

/// `Blocker::never()` spelled out, for callers that want the unblocked
/// `DontKnow`.
pub fn unblocked() -> Blocked<()> {
    Blocked::NotBlocked(NotBlocked::ReallyNotBlocked, ())
}

/// What [`app_def_clauses`] concluded.
pub enum ClauseReduction {
    /// `YesReduction simpl`: the body, instantiated and applied to the rest of the
    /// spine.
    Reduced(TermId, Simplification),
    /// `NoReduction`, stuck for this reason.
    Stuck(NotBlocked, Blocker),
}

/// `appDefE''` (`TypeChecking/Reduce.hs:1002`): reduce `f es` by its clauses,
/// first match wins.
///
/// ```haskell
/// goCls cl es = case cl of
///   [] -> rewrite (NotBlocked (MissingClauses f) ()) (applyE v) rewr es
///   cl : cls -> do
///     if length es < npats then goCls cls es else do
///       (m, es0) <- matchCopatterns pats es0
///       case m of
///         No _                  -> goCls cls es
///         DontKnow _ OnlyLazy _ -> goCls cls es
///         DontKnow _ NonLazy  b -> rewrite b (applyE v) rewr es
///         Yes simpl vs
///           | Just w <- body -> YesReduction simpl $ applySubst (buildSubstitution impossible nvars vs) w `applyE` es1
///           | otherwise      -> rewrite (NotBlocked AbsurdMatch ()) (applyE v) rewr es
/// ```
///
/// Rewrite rules are not ported, so `rewrite` is the identity.  The
/// `couldBeRecursive` / `RecursiveReductions` guard is the reducer's, which
/// gates unfolding before this is called.
pub fn app_def_clauses(
    tc: &mut Tc<'_>,
    f: QNameId,
    clauses: &[crate::syntax_internal::Clause],
    es: &[Elim],
) -> TCM<ClauseReduction> {
    let mut es: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(es);
    for cl in clauses {
        let npats = cl.named_pats.len();
        if es.len() < npats {
            continue;
        }
        let (m, es0) = match_patterns(tc, &cl.named_pats, &es[..npats])?;
        es[..npats].copy_from_slice(&es0);
        match m {
            Match::No(_) | Match::DontKnow(_, OnlyLazy::OnlyLazy, _) => continue,
            Match::DontKnow(_, OnlyLazy::NonLazy, b) => {
                return Ok(match b {
                    Blocked::Blocked(x, ()) => ClauseReduction::Stuck(NotBlocked::ReallyNotBlocked, x),
                    Blocked::NotBlocked(r, ()) => ClauseReduction::Stuck(r, Blocker::always()),
                });
            }
            Match::Yes(simpl, vs) => {
                let Some(body) = cl.body else {
                    return Ok(ClauseReduction::Stuck(NotBlocked::AbsurdMatch, Blocker::always()));
                };
                // `buildSubstitution impossible nvars vs`: variable `i` is
                // `vs ! i`, and a variable the patterns did not bind is
                // `__IMPOSSIBLE__`.
                let nvars = cl.tel.len();
                let mut us: Vec<Option<TermId>> = vec![None; nvars];
                for (i, u) in vs {
                    match us.get_mut(i as usize) {
                        Some(slot) => *slot = Some(u),
                        None => return crate::monad::base::impossible(),
                    }
                }
                let Some(us) = us.into_iter().collect::<Option<Vec<TermId>>>() else {
                    return Err(TCErr::NotImplemented(
                        "a clause with a variable its patterns do not bind \
                         (buildSubstitution's __IMPOSSIBLE__)",
                    ));
                };
                let rho = crate::substitute::parallel_s(&mut tc.st.terms, &us);
                let w = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, body);
                let w = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, w, &es[npats..]);
                return Ok(ClauseReduction::Reduced(w, simpl));
            }
        }
    }
    Ok(ClauseReduction::Stuck(NotBlocked::MissingClauses(f), Blocker::always()))
}

#[cfg(test)]
mod tests;
