//! `Agda.TypeChecking.Patterns.Match`.
//!
//! ```haskell
//! data Match a = Yes Simplification [Arg a]
//!              | No
//!              | DontKnow (Blocked ())
//! ```
//!
//! `matchPatterns ps vs` returns the match result *and the reduced arguments*
//! — the second component is upstream's `MaybeReducedElims`, and dropping it
//! is a correctness bug, not a missed optimisation (§4.2): a caller that
//! re-reduces the arguments gets a different blocker.
//!
//! # Deviations from the Haskell original
//!
//! * `Match`'s `Yes` payload is the list of *instantiations for the pattern
//!   variables*, in the order the variables were bound (outermost first).
//!   Upstream threads them through a `Writer`-ish accumulation in
//!   `matchPattern`; here the accumulator is an explicit `&mut Vec`, which is
//!   the same order and one fewer allocation per pattern.
//! * The `Monoid Match` instance is [`Match::and_then`].  Upstream's `mappend`
//!   is on `Match [Term]`; the absorption laws (`No` beats everything,
//!   `DontKnow` beats `Yes`, `Simplification` is `||`) are exactly preserved
//!   and tested.
//! * Matching is depth-counted.  Upstream recurses on `ConP` subpatterns with
//!   no bound; PORTING.md forbids that, and §6 requires an error rather than a
//!   stack overflow.  The recursion here is on the *pattern*, whose depth is
//!   bounded by the source text rather than by a reduction sequence, but the
//!   counter is cheap and the failure mode it prevents is a SIGSEGV.

use crate::monad::base::{DepthErrorData, TCErr, TCM};
use crate::monad::Tc;
use crate::reduce::whnf;
use crate::syntax_internal::{
    Blocked, DBPatVar, DeBruijnPattern, Elim, NotBlocked, Pattern, Term, TermId,
};
use agda_syntax::common::named_arg;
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

/// `Match a`.
#[derive(Clone, Debug)]
pub enum Match {
    /// The patterns matched; the payload is the substitution for the pattern
    /// variables, innermost binding last.
    Yes(Simplification, Vec<TermId>),
    /// A definite mismatch: this clause can never apply to these arguments.
    No,
    /// Neither: reduction would have to make more progress first.
    DontKnow(Blocked<()>),
}

impl Match {
    /// The `Monoid Match` instance's `mappend`, written as a sequencing
    /// combinator because that is how every caller uses it.
    ///
    /// The absorption order is upstream's and it matters: a definite `No`
    /// beats a `DontKnow`, because knowing that a clause cannot apply lets the
    /// next clause be tried even when an earlier argument is stuck.
    pub fn and_then(self, other: Match) -> Match {
        match (self, other) {
            (Match::No, _) | (_, Match::No) => Match::No,
            (Match::DontKnow(b), Match::DontKnow(c)) => Match::DontKnow(b.combine(c, |_, _| ())),
            (Match::DontKnow(b), _) | (_, Match::DontKnow(b)) => Match::DontKnow(b),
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

/// `matchPatterns`: match a clause's patterns against a spine.
///
/// Returns the result together with the (possibly further reduced) spine, so
/// the caller never has to reduce an argument twice.
pub fn match_patterns(
    tc: &mut Tc<'_>,
    ps: &[agda_syntax::common::NamedArg<DeBruijnPattern>],
    es: &[Elim],
) -> TCM<(Match, SmallVec<[Elim; 6]>)> {
    let mut out: SmallVec<[Elim; 6]> = es.to_vec().into();
    if ps.len() > es.len() {
        // Underapplied: upstream reports this through `NotBlocked Underapplied`
        // rather than as a mismatch, because more arguments may still arrive.
        return Ok((
            Match::DontKnow(Blocked::NotBlocked(NotBlocked::Underapplied, ())),
            out,
        ));
    }
    let mut acc: Vec<TermId> = Vec::new();
    let mut result = Match::Yes(Simplification::NoSimplification, Vec::new());
    for (i, p) in ps.iter().enumerate() {
        let m = match_one(tc, named_arg(p), &mut out, i, &mut acc, 0)?;
        result = result.and_then(m);
        if matches!(result, Match::No) {
            break;
        }
    }
    Ok(match result {
        Match::Yes(s, mut v) => {
            v.extend(acc);
            (Match::Yes(s, v), out)
        }
        other => (other, out),
    })
}

/// `matchPattern`: one pattern against spine slot `at`.
fn match_one(
    tc: &mut Tc<'_>,
    p: &DeBruijnPattern,
    spine: &mut SmallVec<[Elim; 6]>,
    at: usize,
    acc: &mut Vec<TermId>,
    depth: u32,
) -> TCM<Match> {
    if depth > tc.st.depth_limit() {
        return Err(TCErr::DepthExceeded(Box::new(DepthErrorData {
            what: "pattern matching",
            limit: tc.st.depth_limit(),
            call: tc.env.call.clone(),
        })));
    }
    match p {
        // A projection copattern matches a projection elimination and nothing
        // else.
        Pattern::ProjP(_, f) => Ok(match spine[at] {
            Elim::Proj(_, g) if g == *f => Match::Yes(Simplification::NoSimplification, Vec::new()),
            Elim::Proj(..) => Match::No,
            _ => Match::DontKnow(Blocked::NotBlocked(NotBlocked::StuckOn(spine[at]), ())),
        }),

        // Variables and dot patterns match anything and bind it.
        Pattern::VarP(_, DBPatVar { .. }) | Pattern::IApplyP(..) => {
            let Some(v) = spine[at].is_apply() else {
                return Ok(Match::DontKnow(Blocked::NotBlocked(
                    NotBlocked::StuckOn(spine[at]),
                    (),
                )));
            };
            acc.push(v);
            Ok(Match::Yes(Simplification::NoSimplification, Vec::new()))
        }
        Pattern::DotP(_, _) => {
            let Some(v) = spine[at].is_apply() else {
                return Ok(Match::DontKnow(Blocked::NotBlocked(
                    NotBlocked::StuckOn(spine[at]),
                    (),
                )));
            };
            acc.push(v);
            Ok(Match::Yes(Simplification::NoSimplification, Vec::new()))
        }

        Pattern::LitP(_, l) => {
            let Some(v) = spine[at].is_apply() else {
                return Ok(Match::DontKnow(Blocked::NotBlocked(
                    NotBlocked::StuckOn(spine[at]),
                    (),
                )));
            };
            let b = whnf(tc, v)?;
            let w = *b.value();
            store(spine, at, w);
            match tc.st.terms.term(w) {
                Term::Lit(l2) if l2 == *l => {
                    Ok(Match::Yes(Simplification::YesSimplification, Vec::new()))
                }
                Term::Lit(_) | Term::Con(..) => Ok(Match::No),
                _ => Ok(Match::DontKnow(stuck(&b, spine[at]))),
            }
        }

        Pattern::ConP(c, _, args) => {
            let Some(v) = spine[at].is_apply() else {
                return Ok(Match::DontKnow(Blocked::NotBlocked(
                    NotBlocked::StuckOn(spine[at]),
                    (),
                )));
            };
            let b = whnf(tc, v)?;
            let w = *b.value();
            store(spine, at, w);
            match tc.st.terms.term(w) {
                Term::Con(c2, _, _) => {
                    let same = tc.st.terms.con_head(c2).name == tc.st.terms.con_head(*c).name;
                    if !same {
                        return Ok(Match::No);
                    }
                    let mut sub: SmallVec<[Elim; 6]> = tc.st.terms.spine(w).to_vec().into();
                    // The constructor may carry erased parameters in front of
                    // its own arguments; the pattern list is authoritative.
                    let skip = sub.len().saturating_sub(args.len());
                    if sub.len() < args.len() {
                        return Ok(Match::DontKnow(Blocked::NotBlocked(
                            NotBlocked::Underapplied,
                            (),
                        )));
                    }
                    let mut r = Match::Yes(Simplification::YesSimplification, Vec::new());
                    for (k, ap) in args.iter().enumerate() {
                        let m = match_one(tc, named_arg(ap), &mut sub, skip + k, acc, depth + 1)?;
                        r = r.and_then(m);
                        if matches!(r, Match::No) {
                            break;
                        }
                    }
                    Ok(r)
                }
                Term::Lit(_) => Ok(Match::No),
                _ => Ok(Match::DontKnow(stuck(&b, spine[at]))),
            }
        }

        // Higher inductive types' path constructors: treated as neutral, since
        // `primHComp` is not implemented (see `reduce`'s "what is stubbed").
        Pattern::DefP(..) => Ok(Match::DontKnow(Blocked::NotBlocked(
            NotBlocked::StuckOn(spine[at]),
            (),
        ))),
    }
}

/// Write the reduced argument back: §4.2's `MaybeReduced`, which "is not an
/// optimisation, it is *required for correctness*".
fn store(spine: &mut SmallVec<[Elim; 6]>, at: usize, w: TermId) {
    spine[at] = match spine[at] {
        Elim::Apply(i, _) => Elim::Apply(i, w),
        Elim::IApply(x, y, _) => Elim::IApply(x, y, w),
        e @ Elim::Proj(..) => e,
    };
}

/// `stuckOn` for a blocked argument: a meta keeps its blocker, anything else
/// becomes `StuckOn` the elimination that failed to reduce (§4.5).
fn stuck(b: &Blocked<TermId>, e: Elim) -> Blocked<()> {
    match b {
        Blocked::Blocked(x, _) => Blocked::Blocked(x.clone(), ()),
        Blocked::NotBlocked(w, _) => Blocked::NotBlocked(w.stuck_on(e), ()),
    }
}

/// `Blocker::never()` spelled out, for callers that want the unblocked
/// `DontKnow`.
pub fn unblocked() -> Blocked<()> {
    Blocked::NotBlocked(NotBlocked::ReallyNotBlocked, ())
}

#[cfg(test)]
mod tests;
