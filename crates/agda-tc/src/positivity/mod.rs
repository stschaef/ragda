//! `Agda.TypeChecking.Positivity.*`: the strict-positivity checker.
//!
//! The subtree has four parts:
//!
//! * [`occurrence`] — `Positivity/Occurrence.hs`: the [`Occurrence`] lattice,
//!   the [`occurrence::OccursPath`] that says *where* an occurrence was found,
//!   and the [`occurrence::Node`]/[`occurrence::Edge`] of the occurrence graph.
//! * [`graph`] — the graph half of `Positivity/OccurrenceAnalysis.hs`: building
//!   the graph, its strongly connected components, and
//!   [`graph::OccGraph::transitive_occurrence`], the closure query.
//! * [`analysis`] — the traversal half: walking a definition's internal syntax
//!   and emitting edges.
//! * this module — `Positivity.hs`'s `checkStrictlyPositive`: turning the
//!   closure into a verdict.
//!
//! # The standing rule
//!
//! Reporting a datatype strictly positive when it is not admits a proof of
//! `False`.  Upstream's `NotStrictlyPositive` is in `errorWarnings`
//! (`crates/agda-driver/src/interaction/options/warnings.rs`), i.e. it cannot
//! be switched off and it fails the build.
//!
//! So the verdict type is [`Positivity`], with **three** cases, not two:
//! `StrictlyPositive`, `NotStrictlyPositive`, and
//! [`Positivity::CannotDecide`].  There is no path from an incomplete analysis
//! to `StrictlyPositive`: [`decide_positivity`] checks
//! [`graph::OccGraph::is_complete`] *before* it looks at the closure at all, so
//! a traversal that met syntax it does not understand can only answer "cannot
//! decide".  [`Positivity::is_strictly_positive`] is the only accessor the
//! caller should branch on and it is `true` for exactly one variant.
//!
//! The traversal backs this up a second time: wherever it gives up it *also*
//! emits a [`Occurrence::Mixed`] edge, so a caller that ignored
//! `CannotDecide` entirely would still be told "not strictly positive" rather
//! than "fine".  See [`graph::Incompleteness`].
//!
//! # Dialect note
//!
//! Mikan changes the *rule*, not just the plumbing: `mikan 21fcc92e44`
//! ("make pattern matching strictly positive") gives matched arguments a
//! `StrictPos` occurrence where Agda gives `Mixed`, which **accepts data
//! declarations Agda rejects** (`test/Succeed/Issue602-3.agda`).  That is a
//! runtime switch — [`PositivityPolicy::matched_args`] — and never a `#[cfg]`;
//! see [`PositivityPolicy`] for the full list and `docs/MIKAN-DIVERGENCE.md`
//! §3.11 for the commits.

pub mod analysis;
pub mod check;
pub mod graph;
pub mod occurrence;

use crate::dialect::DialectPolicy;
use crate::syntax_internal::QNameId;
use graph::{Incompleteness, OccGraph};
use occurrence::{Node, Occurrence};

/* -------------------------------------------------------------------------- */
/* The dialect policy for this pass                                           */
/* -------------------------------------------------------------------------- */

/// The knobs the positivity checker reads, resolved once from a
/// [`DialectPolicy`] and the pragma options.
///
/// This exists as a separate struct rather than as more fields on
/// [`DialectPolicy`] for one reason only: `dialect.rs` is not this agent's to
/// edit, and two of these knobs (`sort_occurrence`, `enabled`) are *option*
/// state rather than dialect state, so they would not belong there anyway.
/// The two that are genuinely dialect forks — [`Self::matched_args`] and
/// [`Self::under_inf`] — should migrate to `DialectPolicy` as
/// `matched_args_strictly_positive: bool`, exactly as
/// `docs/MIKAN-DIVERGENCE.md` §"DialectPolicy" already specifies.  Until then
/// [`PositivityPolicy::from_dialect`] derives them, so there is still exactly
/// one place that knows which dialect implies what.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PositivityPolicy {
    /// Is the check run at all?  `DialectPolicy::positivity`, and separately
    /// `--no-positivity-check` / a `NO_POSITIVITY_CHECK` pragma.
    ///
    /// Switching this off does **not** make the answer `StrictlyPositive`; it
    /// makes it [`Positivity::NotChecked`].  Upstream reaches the same place by
    /// simply not emitting the warning.
    pub enabled: bool,

    /// The occurrence given to an argument that a clause pattern-matches on.
    ///
    /// * Agda: [`Occurrence::Mixed`].  Matching on an argument tells you
    ///   nothing about how it occurs, so the conservative answer is "both
    ///   signs".
    /// * Mikan (`21fcc92e44`): [`Occurrence::StrictPos`].  The commit message
    ///   is explicit that this "makes it possible to derive a contradiction
    ///   from the assumption of a *strictly positive* witness of excluded
    ///   middle" — that is, Mikan knows it is weakening the rule and wants the
    ///   weaker rule.
    ///
    /// This is the one place in the whole subtree where the two dialects
    /// *disagree about which programs are legal*, and the disagreement runs in
    /// the accepting direction: Mikan accepts data declarations Agda rejects.
    /// A Mikan-policy run of this checker is therefore **not** evidence that
    /// Agda would accept the same file, and `conformance` must not treat it as
    /// such.
    pub matched_args: Occurrence,

    /// Does the `∞` builtin exist, so that an occurrence under it is
    /// [`Occurrence::GuardPos`] rather than ordinary?
    ///
    /// Agda: yes (musical coinduction).  Mikan deletes it, and
    /// `OccursPath` loses `UnderInf` accordingly
    /// (`docs/MIKAN-DIVERGENCE.md` §3.11).  The `UnderInf` variant stays in
    /// [`occurrence::OccursPath`] because it is part of the union; this switch
    /// is what keeps Mikan from constructing one.
    pub under_inf: bool,

    /// The occurrence to compose with when descending from a `Term` into a
    /// `Sort` (upstream `sortOccurrence`, issue #8688).
    ///
    /// [`Occurrence::Mixed`] without `--cumulativity` (distinct universes are
    /// unrelated, so a sort's dependencies are compared invariantly),
    /// [`Occurrence::JustPos`] with it.
    ///
    /// Deliberately never [`Occurrence::StrictPos`]: both give `Covariant`
    /// polarity, but only `StrictPos` would pass the positivity check, and
    /// `data D : Setω where c : Set (f D) → D` must not.
    pub sort_occurrence: Occurrence,
}

impl PositivityPolicy {
    /// The policy implied by a dialect, with `--cumulativity` off and the
    /// check on.
    #[must_use]
    pub const fn from_dialect(d: DialectPolicy) -> PositivityPolicy {
        PositivityPolicy {
            enabled: d.positivity,
            // mikan 21fcc92e44.  See the field's documentation: this is a
            // semantic fork, not a refactor.
            matched_args: if d.is_mikan() {
                Occurrence::StrictPos
            } else {
                Occurrence::Mixed
            },
            // `∞` is musical coinduction, which Mikan deletes.
            under_inf: d.guardedness,
            sort_occurrence: Occurrence::Mixed,
        }
    }

    /// `--cumulativity`.
    #[must_use]
    pub const fn with_cumulativity(mut self, on: bool) -> PositivityPolicy {
        self.sort_occurrence = if on {
            Occurrence::JustPos
        } else {
            Occurrence::Mixed
        };
        self
    }

    /// A `NO_POSITIVITY_CHECK` pragma on the definition or its mutual block.
    #[must_use]
    pub const fn with_check(mut self, on: bool) -> PositivityPolicy {
        self.enabled = self.enabled && on;
        self
    }
}

impl Default for PositivityPolicy {
    fn default() -> PositivityPolicy {
        PositivityPolicy::from_dialect(DialectPolicy::agda())
    }
}

/* -------------------------------------------------------------------------- */
/* The verdict                                                                */
/* -------------------------------------------------------------------------- */

/// What the checker concluded about one definition.
///
/// Three cases, and the third is the point — see the [module
/// documentation](self#the-standing-rule).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Positivity {
    /// The definition occurs in itself only strictly positively, or not at
    /// all.  The occurrence round the loop is `StrictPos`, `GuardPos` or
    /// `Unused`.
    StrictlyPositive {
        /// The occurrence of the definition in itself, round the cycle.
        loop_occurrence: Occurrence,
    },
    /// The definition occurs in itself negatively, or positively but not
    /// strictly.  This is upstream's `NotStrictlyPositive` warning, which is in
    /// `errorWarnings` and is therefore fatal.
    NotStrictlyPositive {
        name: QNameId,
        /// The occurrence of the definition in itself, round the cycle:
        /// `Mixed`, `JustNeg` or `JustPos`.
        loop_occurrence: Occurrence,
        /// The witness for the error message: the cycle that shows it.
        ///
        /// `None` when the graph has the edge but no recorded path, which
        /// happens only in hand-built test graphs.
        because: Option<occurrence::OccursWhere>,
    },
    /// The analysis could not see enough of the definition to answer.
    ///
    /// **This is not a pass.**  It is the honest answer when the traversal met
    /// syntax it does not handle, a definition it could not look up, or a
    /// normalisation it could not perform — any of which could be hiding an
    /// occurrence, and a hidden occurrence is exactly how a non-positive
    /// datatype would slip through.
    CannotDecide {
        name: QNameId,
        /// Everything the traversal gave up on, in the order it met them.
        why: Vec<Incompleteness>,
    },
    /// The check was switched off, by `--no-positivity-check` or a
    /// `NO_POSITIVITY_CHECK` pragma.
    ///
    /// Also not a pass: it is the user taking responsibility.  Kept distinct
    /// from [`Positivity::CannotDecide`] because the two want different
    /// diagnostics — one is the user's choice, the other is this port's gap.
    NotChecked { name: QNameId },
}

impl Positivity {
    /// Is this a verdict that permits the definition?
    ///
    /// `true` for exactly one variant.  Every other variant — including
    /// [`Positivity::CannotDecide`] — is `false`, and that asymmetry is the
    /// soundness property of this module.
    #[must_use]
    pub fn is_strictly_positive(&self) -> bool {
        matches!(self, Positivity::StrictlyPositive { .. })
    }

    /// Should the caller reject the program?
    ///
    /// `NotChecked` is the one non-positive verdict that does not reject:
    /// the user asked for it.
    #[must_use]
    pub fn is_rejected(&self) -> bool {
        matches!(
            self,
            Positivity::NotStrictlyPositive { .. } | Positivity::CannotDecide { .. }
        )
    }
}

/// How recursive a record is, which decides whether it may have eta and
/// whether it must declare its inductivity.
///
/// Upstream's `case loop of` ladder in `checkStrictlyPositive`, turned into a
/// value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RecordRecursion {
    /// `Unused`: the record does not mention itself.
    NotRecursive,
    /// `GuardPos`: recursive but guarded.  `checkInduction` applies — the
    /// record must have been declared `inductive` or `coinductive`.
    Guarded,
    /// `StrictPos`: recursive and *unguarded*.  Eta must be switched off
    /// (`unguardedRecord`) and `checkInduction` applies.
    Unguarded,
}

/* -------------------------------------------------------------------------- */
/* checkStrictlyPositive                                                      */
/* -------------------------------------------------------------------------- */

/// The `loop <= JustPos` test of `checkStrictlyPositive`, plus the
/// completeness gate.
///
/// The order of the two tests is the load-bearing part: completeness is
/// checked *first*, so there is no arrangement of the graph that produces
/// `StrictlyPositive` out of an analysis that gave up.
#[must_use]
pub fn decide_positivity(g: &OccGraph, policy: PositivityPolicy, q: QNameId) -> Positivity {
    if !policy.enabled {
        return Positivity::NotChecked { name: q };
    }
    if !g.is_complete() {
        return Positivity::CannotDecide {
            name: q,
            why: g.incompleteness().to_vec(),
        };
    }
    let node = Node::DefNode(q);
    let loop_occurrence = g.transitive_occurrence(node, node);
    // The derived `Ord` is by information content:
    // `Mixed < JustNeg < JustPos < StrictPos < GuardPos < Unused`.
    if loop_occurrence <= Occurrence::JustPos {
        Positivity::NotStrictlyPositive {
            name: q,
            loop_occurrence,
            because: g.edge(node, node).map(|e| e.witness.clone()),
        }
    } else {
        Positivity::StrictlyPositive { loop_occurrence }
    }
}

/// The record half of `checkStrictlyPositive`: given a verdict that was not a
/// rejection, how recursive is the record?
///
/// Returns `None` when the verdict was not [`Positivity::StrictlyPositive`] —
/// there is nothing to say about the recursion of a record that has already
/// been rejected, and in particular a `CannotDecide` record must not be
/// silently treated as `NotRecursive` (which would leave eta on).
#[must_use]
pub fn record_recursion(v: &Positivity) -> Option<RecordRecursion> {
    let Positivity::StrictlyPositive { loop_occurrence } = v else {
        return None;
    };
    // Upstream's ladder, in order.  The earlier arms of that ladder
    // (`o <= StrictPos` reached with `o` negative) are unreachable here
    // because `decide_positivity` has already rejected those.
    Some(match *loop_occurrence {
        o if o <= Occurrence::StrictPos => RecordRecursion::Unguarded,
        o if o <= Occurrence::GuardPos => RecordRecursion::Guarded,
        _ => RecordRecursion::NotRecursive,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dialect::DialectPolicy;

    fn q(n: u32) -> QNameId {
        QNameId(n)
    }

    fn d(n: u32) -> Node {
        Node::DefNode(q(n))
    }

    /// `data D : Set where c : D → D` — `D` to the left of an arrow.
    fn negative_self_reference() -> OccGraph {
        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(0), Occurrence::JustNeg);
        g
    }

    /// `data N : Set where s : N → N` read strictly positively, i.e. the
    /// argument is to the *right* of every arrow.
    fn positive_self_reference() -> OccGraph {
        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(0), Occurrence::StrictPos);
        g
    }

    #[test]
    fn a_negative_self_reference_is_rejected() {
        let v = decide_positivity(&negative_self_reference(), PositivityPolicy::default(), q(0));
        assert!(!v.is_strictly_positive());
        assert!(v.is_rejected());
        assert!(matches!(v, Positivity::NotStrictlyPositive { .. }));
    }

    #[test]
    fn a_strictly_positive_self_reference_is_accepted() {
        let v = decide_positivity(&positive_self_reference(), PositivityPolicy::default(), q(0));
        assert!(v.is_strictly_positive());
        assert!(!v.is_rejected());
    }

    #[test]
    fn a_definition_that_does_not_mention_itself_is_accepted() {
        let g = OccGraph::new();
        let v = decide_positivity(&g, PositivityPolicy::default(), q(0));
        assert_eq!(
            v,
            Positivity::StrictlyPositive {
                loop_occurrence: Occurrence::Unused
            }
        );
    }

    /// The soundness test.  A graph that would otherwise pass must **not**
    /// pass once the traversal has admitted it did not understand something.
    #[test]
    fn an_incomplete_graph_can_never_answer_strictly_positive() {
        for reason in [
            Incompleteness::UnsupportedTerm("Dummy"),
            Incompleteness::MissingDefinition("q"),
            Incompleteness::NotNormalised("constructor telescope"),
            Incompleteness::Unported("path boundary"),
        ] {
            // Start from the graph that *does* pass.
            let mut g = positive_self_reference();
            assert!(decide_positivity(&g, PositivityPolicy::default(), q(0)).is_strictly_positive());
            g.note_incomplete(reason.clone());
            let v = decide_positivity(&g, PositivityPolicy::default(), q(0));
            assert!(!v.is_strictly_positive(), "{reason:?} still passed");
            assert!(v.is_rejected(), "{reason:?} was not rejected");
            assert!(matches!(v, Positivity::CannotDecide { .. }));
        }
    }

    /// Likewise for the empty graph, which is the shape a traversal that bailed
    /// out immediately would leave behind.  An empty *complete* graph means
    /// "no self-reference" and passes; an empty *incomplete* graph means "I saw
    /// nothing and I know why" and must not.
    #[test]
    fn an_empty_but_incomplete_graph_does_not_pass() {
        let mut g = OccGraph::new();
        g.note_incomplete(Incompleteness::UnsupportedTerm("Dummy"));
        assert!(!decide_positivity(&g, PositivityPolicy::default(), q(0)).is_strictly_positive());
    }

    #[test]
    fn switching_the_check_off_is_not_a_pass_either() {
        let policy = PositivityPolicy::default().with_check(false);
        let v = decide_positivity(&negative_self_reference(), policy, q(0));
        assert_eq!(v, Positivity::NotChecked { name: q(0) });
        assert!(!v.is_strictly_positive());
        // But it does not reject: the user asked for this.
        assert!(!v.is_rejected());
    }

    #[test]
    fn the_check_is_off_when_the_dialect_switch_is_off() {
        let mut d = DialectPolicy::agda();
        d.positivity = false;
        assert!(!PositivityPolicy::from_dialect(d).enabled);
    }

    /* ---- record recursion ---- */

    #[test]
    fn record_recursion_follows_the_loop_occurrence() {
        let cases = [
            (Occurrence::Unused, RecordRecursion::NotRecursive),
            (Occurrence::GuardPos, RecordRecursion::Guarded),
            (Occurrence::StrictPos, RecordRecursion::Unguarded),
        ];
        for (loop_occurrence, expected) in cases {
            let v = Positivity::StrictlyPositive { loop_occurrence };
            assert_eq!(record_recursion(&v), Some(expected), "for {loop_occurrence:?}");
        }
    }

    /// A record whose positivity could not be decided has no recursion answer.
    /// Answering `NotRecursive` would leave eta on for a record that may be
    /// unguardedly recursive, which is its own soundness hole.
    #[test]
    fn an_undecided_record_has_no_recursion_verdict() {
        let v = Positivity::CannotDecide {
            name: q(0),
            why: vec![Incompleteness::Unported("records")],
        };
        assert_eq!(record_recursion(&v), None);
    }

    /* ---- the dialect fork ---- */

    /// The Mikan divergence, stated as a test rather than as prose.
    ///
    /// Agda gives a matched argument `Mixed`; Mikan gives it `StrictPos`.  On
    /// a definition whose *only* self-occurrence comes through a match, the
    /// two dialects therefore reach opposite verdicts — and Mikan's is the
    /// accepting one.
    #[test]
    fn mikan_accepts_a_matched_self_occurrence_that_agda_rejects() {
        let agda = PositivityPolicy::from_dialect(DialectPolicy::agda());
        let mikan = PositivityPolicy::from_dialect(DialectPolicy::mikan());
        assert_eq!(agda.matched_args, Occurrence::Mixed);
        assert_eq!(mikan.matched_args, Occurrence::StrictPos);

        // The graph the traversal would build for `D` whose sole loop is
        // through a matched argument.
        let build = |matched: Occurrence| {
            let mut g = OccGraph::new();
            g.add_raw_edge(d(0), d(0), matched);
            g
        };

        assert!(
            !decide_positivity(&build(agda.matched_args), agda, q(0)).is_strictly_positive(),
            "Agda must reject a Mixed self-occurrence"
        );
        assert!(
            decide_positivity(&build(mikan.matched_args), mikan, q(0)).is_strictly_positive(),
            "Mikan accepts what Agda rejects (mikan 21fcc92e44)"
        );
    }

    /// `∞` exists in Agda and not in Mikan, so `GuardPos` — the occurrence
    /// that makes a recursive record *guarded* — is reachable in one dialect
    /// and not the other.
    #[test]
    fn under_inf_is_an_agda_only_concept() {
        assert!(PositivityPolicy::from_dialect(DialectPolicy::agda()).under_inf);
        assert!(!PositivityPolicy::from_dialect(DialectPolicy::mikan()).under_inf);
    }

    /// `sortOccurrence` is `JustPos` with `--cumulativity` and `Mixed`
    /// without, and is *never* `StrictPos` — issue #8688.
    #[test]
    fn the_sort_occurrence_is_never_strictly_positive() {
        for on in [false, true] {
            let p = PositivityPolicy::default().with_cumulativity(on);
            assert!(p.sort_occurrence < Occurrence::StrictPos);
        }
        assert_eq!(
            PositivityPolicy::default()
                .with_cumulativity(true)
                .sort_occurrence,
            Occurrence::JustPos
        );
        assert_eq!(
            PositivityPolicy::default()
                .with_cumulativity(false)
                .sort_occurrence,
            Occurrence::Mixed
        );
    }
}
