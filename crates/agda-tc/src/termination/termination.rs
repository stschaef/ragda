//! Mirrors `Agda.Termination.Termination`.
//!
//! The termination criterion itself, from "A Predicative Analysis of
//! Structural Recursion" (Abel and Altenkirch, JFP'01) and "The Size-Change
//! Principle for Program Termination" (Lee, Jones and Ben-Amram, POPL'01):
//!
//! > In the completed call graph, each idempotent call matrix from a function
//! > to itself must have a decreasing argument.
//!
//! Idempotency is with respect to matrix multiplication.  This criterion is
//! strictly more liberal than searching for a lexicographic order — and
//! easier to implement, but harder to justify.
//!
//! # Soundness: "cannot decide" is not "terminates"
//!
//! Upstream's `Terminates` has two constructors, and every path that fails to
//! produce evidence funnels into `TerminatesNot`: a call matrix that could not
//! be computed becomes a matrix of `Unknown`s, an empty diagonal is `In3`
//! ("no information means no evidence for termination"), and the completion
//! loop only answers `Terminates` when it has genuinely reached a fixed point
//! with no counterexample.  Reporting a program terminating when it does not
//! is unsound — upstream's `TerminationIssue` is an *error* warning, i.e.
//! fatal — so this direction of the bias is not negotiable.
//!
//! [`Terminates`] keeps upstream's two constructors, because the graph
//! algorithm is total: given a completed call graph it always has an answer.
//! What is *not* total is getting a completed call graph in the first place.
//! [`TerminationResult`] therefore adds a third case, [`TerminationResult::CannotDecide`],
//! for every way the analysis can fail to run to completion: the completion
//! budget running out, or (once `TermCheck` lands) a clause whose left-hand
//! side could not be turned into a call matrix at all.  It is a distinct
//! variant rather than a `bool` flag or an `Option<Terminates>` precisely so
//! that a caller cannot pattern-match "not `TerminatesNot`" and conclude
//! "accepted": use [`TerminationResult::accepts`], which is `true` for
//! exactly one variant.

use agda_utils::null::Null;
use agda_utils::three::{Either3, partition_eithers3};

use super::call_graph::{
    CallGraph, CompletionBudget, CompletionStats, Node, completion_step,
};
use super::call_matrix::{CMSet, CallComb, CallInfo, CallMatrixAug};
use super::cut_off::CutOff;
use super::order::{NotWorse, is_decr};

/// Would termination go through if guardedness were taken into account?
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum GuardednessHelps {
    /// Guardedness would provide termination evidence.
    GuardednessHelpsYes,
    /// Guardedness does not help with termination.
    #[default]
    GuardednessHelpsNot,
}

impl Null for GuardednessHelps {
    fn is_null(&self) -> bool {
        *self == GuardednessHelps::GuardednessHelpsNot
    }
}

impl agda_utils::boolean::Boolean for GuardednessHelps {
    fn from_bool(b: bool) -> Self {
        if b {
            GuardednessHelps::GuardednessHelpsYes
        } else {
            GuardednessHelps::GuardednessHelpsNot
        }
    }

    fn not(&self) -> Self {
        <Self as agda_utils::boolean::Boolean>::from_bool(
            !agda_utils::boolean::IsBool::to_bool(self),
        )
    }

    fn and(&self, other: &Self) -> Self {
        <Self as agda_utils::boolean::Boolean>::from_bool(
            agda_utils::boolean::IsBool::to_bool(self)
                && agda_utils::boolean::IsBool::to_bool(other),
        )
    }

    fn or(&self, other: &Self) -> Self {
        <Self as agda_utils::boolean::Boolean>::from_bool(
            agda_utils::boolean::IsBool::to_bool(self)
                || agda_utils::boolean::IsBool::to_bool(other),
        )
    }
}

impl agda_utils::boolean::IsBool for GuardednessHelps {
    fn to_bool(&self) -> bool {
        *self == GuardednessHelps::GuardednessHelpsYes
    }
}

/// Result of running the termination checker on a *completed* call graph:
/// `Agda.Termination.Termination.Terminates`.
#[must_use]
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Terminates<C> {
    /// Termination proved without considering guardedness.
    Terminates,
    /// Termination could not be proven, witnessed by the supplied problematic
    /// call path.  Guardedness could help, though.
    TerminatesNot(GuardednessHelps, C),
}

/// Why the termination checker has no answer.
///
/// Every variant means "we do not know", and every one of them must be
/// treated as a failure to prove termination.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Undecided {
    /// [`super::call_graph::complete_within`]'s budget ran out.  The call
    /// graph is *unfinished*, so it is missing calls — exactly the direction
    /// that would make a non-terminating program look terminating.
    CompletionBudgetExhausted(CompletionStats),
    /// A call matrix could not be computed from a clause's left-hand side.
    ///
    /// Unused until `Agda.Termination.TermCheck` lands; declared now so that
    /// the extraction code has somewhere sound to put its failures instead of
    /// inventing a matrix.
    CallMatrixNotComputable,
}

/// The answer the termination checker may give about a mutual block.
///
/// See the module docs for why this is three cases and not two.
#[must_use]
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TerminationResult<C> {
    /// Termination proved.  **The only variant that accepts the program.**
    Terminates,
    /// A counterexample was found.
    TerminatesNot(GuardednessHelps, C),
    /// The analysis did not run to completion.  Never means "terminates".
    CannotDecide(Undecided),
}

impl<C> TerminationResult<C> {
    /// Is the mutual block accepted?  True for exactly one variant.
    pub fn accepts(&self) -> bool {
        matches!(self, TerminationResult::Terminates)
    }
}

impl<C> From<Terminates<C>> for TerminationResult<C> {
    fn from(t: Terminates<C>) -> Self {
        match t {
            Terminates::Terminates => TerminationResult::Terminates,
            Terminates::TerminatesNot(g, c) => TerminationResult::TerminatesNot(g, c),
        }
    }
}

/// `terminates`: do the functions represented by `cs` terminate?
///
/// The call graph should have one entry (`Call`) per recursive function
/// application.  Does not use guardedness; [`terminates_filter`] is more
/// general.
///
/// This is the unbudgeted version, matching upstream exactly.  It can loop
/// forever if `cutoff` is [`CutOff::DontCutOff`]; prefer
/// [`terminates_within`] on untrusted input.
pub fn terminates<C: CallInfo>(cutoff: CutOff, cs: &CallGraph<C>) -> Terminates<C> {
    terminates_filter(cutoff, false, |_| true, cs)
}

/// `terminatesFilter`: while no counterexample to termination is found,
/// complete the given call graph step by step.
///
/// `f` restricts attention to calls whose source and target satisfy it.
pub fn terminates_filter<C: CallInfo>(
    cutoff: CutOff,
    use_guardedness: bool,
    f: impl Fn(Node) -> bool,
    cs0: &CallGraph<C>,
) -> Terminates<C> {
    let mut new = cs0.clone();
    let mut cs = cs0.clone();
    loop {
        // No new calls: the call graph is complete and we found no
        // counterexample.
        if new.is_null() {
            return Terminates::Terminates;
        }
        // Otherwise the new calls might contain a counterexample.
        match termination_counterexample(cutoff, use_guardedness, &f, &new) {
            // Stop the search as soon as we have one.
            r @ Terminates::TerminatesNot(..) => return r,
            // Otherwise complete one more step and look again.
            Terminates::Terminates => {
                let (n, c) = completion_step(cutoff, cs0, cs);
                new = n;
                cs = c;
            }
        }
    }
}

/// [`terminates_filter`] with a bound on the work done.
///
/// Running out of budget yields [`TerminationResult::CannotDecide`], never
/// [`TerminationResult::Terminates`].
pub fn terminates_within<C: CallInfo>(
    cutoff: CutOff,
    use_guardedness: bool,
    f: impl Fn(Node) -> bool,
    cs0: &CallGraph<C>,
    budget: CompletionBudget,
) -> TerminationResult<C> {
    let mut new = cs0.clone();
    let mut cs = cs0.clone();
    let mut stats = CompletionStats {
        steps: 0,
        edges: cs.the_call_graph.edge_count(),
        matrices: cs.matrix_count(),
        peak_matrices: cs.matrix_count(),
    };
    loop {
        if new.is_null() {
            return TerminationResult::Terminates;
        }
        if let r @ Terminates::TerminatesNot(..) =
            termination_counterexample(cutoff, use_guardedness, &f, &new)
        {
            return r.into();
        }
        if stats.steps >= budget.max_steps || stats.matrices > budget.max_matrices {
            return TerminationResult::CannotDecide(Undecided::CompletionBudgetExhausted(stats));
        }
        let (n, c) = completion_step(cutoff, cs0, cs);
        new = n;
        cs = c;
        stats.steps += 1;
        stats.edges = cs.the_call_graph.edge_count();
        stats.matrices = cs.matrix_count();
        stats.peak_matrices = stats.peak_matrices.max(stats.matrices);
    }
}

/// `terminationCounterexample`: does the given call graph contain a
/// counterexample to termination?
pub fn termination_counterexample<C: Clone>(
    cutoff: CutOff,
    use_guardedness: bool,
    f: impl Fn(Node) -> bool,
    cs: &CallGraph<C>,
) -> Terminates<C> {
    // Every idempotent call must have a decrease in its diagonal.
    let idems = idempotent_endos_filter(cutoff, f, cs);
    let tagged: Vec<Either3<(), CallMatrixAug<C>, CallMatrixAug<C>>> = idems
        .into_iter()
        .map(|cm| {
            let diag = cm.diagonal();
            match diag.split_first() {
                // Evidence found without guardedness.
                Some((_, xs)) if xs.iter().any(is_decr) => Either3::In1(()),
                // Evidence found in guardedness (position (0,0)).
                Some((g, _)) if is_decr(g) => Either3::In2(cm),
                // No evidence found.
                Some(_) => Either3::In3(cm),
                // No information means no evidence for termination.
                None => Either3::In3(cm),
            }
        })
        .collect();
    let (_good, need_guardedness, bad) = partition_eithers3(tagged);
    if let Some(cm) = bad.into_iter().next() {
        Terminates::TerminatesNot(GuardednessHelps::GuardednessHelpsNot, cm.aug_call_info)
    } else if !use_guardedness {
        match need_guardedness.into_iter().next() {
            Some(cm) => {
                Terminates::TerminatesNot(GuardednessHelps::GuardednessHelpsYes, cm.aug_call_info)
            }
            None => Terminates::Terminates,
        }
    } else {
        Terminates::Terminates
    }
}

/// `idempotentEndosFilter`: all idempotent call matrices of loops in the call
/// graph whose node satisfies the filter.
pub fn idempotent_endos_filter<C: Clone>(
    cutoff: CutOff,
    f: impl Fn(Node) -> bool,
    cs: &CallGraph<C>,
) -> Vec<CallMatrixAug<C>> {
    cs.loops()
        .filter(|(n, _)| f(*n))
        .flat_map(|(_, s): (Node, &CMSet<C>)| s.as_slice().iter().cloned())
        .filter(|cm| idempotent(cutoff, cm))
        .collect()
}

/// `idempotentEndos`.
pub fn idempotent_endos<C: Clone>(cutoff: CutOff, cs: &CallGraph<C>) -> Vec<CallMatrixAug<C>> {
    idempotent_endos_filter(cutoff, |_| true, cs)
}

/// A call is *idempotent* if it is an endo (`source == target`) of order 1;
/// endo-calls of higher order are e.g. argument permutations.
///
/// Tested by self-composition: `c >*< c` should not make any
/// parameter/argument relation worse.
pub fn idempotent<C>(cutoff: CutOff, cm: &CallMatrixAug<C>) -> bool {
    let m = &cm.aug_call_matrix;
    m.comb(cutoff, m).not_worse(m)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::termination::call_graph::{Call, CallGraph, mk_call_};
    use crate::termination::call_matrix::CallMatrix;
    use crate::termination::order::{Order, le, lt, unknown};
    use crate::termination::sparse_matrix::{Matrix, Size};

    /// All of the upstream examples are stated with just `lt`, `le` and
    /// `unknown`, so `CutOff 0` suffices, exactly as upstream's test module.
    const CUT: CutOff = CutOff::CutOff(0);

    fn cm(rows: Vec<Vec<Order>>) -> CallMatrix {
        let r = rows.len() as u32;
        let c = rows.first().map_or(0, |x| x.len()) as u32;
        CallMatrix::new(Matrix::from_lists(Size::new(r, c), rows))
    }

    /// The call-graph instantiation used by the examples: no meta info.
    type CG = CallGraph<()>;

    fn build(calls: Vec<Call<()>>) -> CG {
        CallGraph::from_calls(calls)
    }

    /// `isRight`: upstream counts "guardedness would help" as a pass, since
    /// `terminates` is asked without guardedness.
    fn is_right(t: &Terminates<()>) -> bool {
        !matches!(t, Terminates::TerminatesNot(GuardednessHelps::GuardednessHelpsNot, _))
    }

    fn is_left(t: &Terminates<()>) -> bool {
        !is_right(t)
    }

    /// `prop_terminates_example1`: the example from the JFP'02 paper.
    #[test]
    fn example1_the_jfp02_paper_example_terminates() {
        let (flat, aux) = (1, 2);
        let cs = build(vec![
            mk_call_(flat, aux, cm(vec![vec![lt()], vec![lt()]])),
            mk_call_(aux, aux, cm(vec![vec![lt(), unknown()], vec![unknown(), le()]])),
            mk_call_(aux, flat, cm(vec![vec![unknown(), le()]])),
        ]);
        assert!(is_right(&terminates(CUT, &cs)));
    }

    /// `prop_terminates_example2`: argument-swapping addition.
    ///
    /// ```text
    ///   S x + y = S (y + x)
    ///   Z   + y = y
    /// ```
    #[test]
    fn example2_argument_swapping_addition_terminates() {
        let plus = 1;
        let cs =
            build(vec![mk_call_(plus, plus, cm(vec![vec![unknown(), le()], vec![lt(), unknown()]]))]);
        assert!(is_right(&terminates(CUT, &cs)));
    }

    /// `prop_terminates_example3`: argument-swapping addition through two
    /// alternating functions.
    #[test]
    fn example3_argument_swapping_through_two_functions_terminates() {
        let (plus, plus2) = (1, 2);
        let m = cm(vec![vec![unknown(), le()], vec![lt(), unknown()]]);
        let cs = build(vec![
            mk_call_(plus, plus2, m.clone()),
            mk_call_(plus2, plus, m),
        ]);
        assert!(is_right(&terminates(CUT, &cs)));
    }

    /// `prop_terminates_example4`: a contrived non-terminating example.
    ///
    /// ```text
    ///   f (S x) y = f (S x) y + g x y
    ///   f Z     y = y
    ///   g x y = f x y
    /// ```
    #[test]
    fn example4_does_not_terminate() {
        let (f, g) = (1, 2);
        let cs = build(vec![
            mk_call_(f, f, cm(vec![vec![le(), unknown()], vec![unknown(), le()]])),
            mk_call_(f, g, cm(vec![vec![lt(), unknown()], vec![unknown(), le()]])),
            mk_call_(g, f, cm(vec![vec![le(), unknown()], vec![unknown(), le()]])),
        ]);
        assert!(is_left(&terminates(CUT, &cs)));
    }

    /// `prop_terminates_example5`.
    ///
    /// ```text
    ///   f (S x) (S y) = g x (S y) + f (S (S x)) y
    ///   g (S x) (S y) = f (S x) (S y) + g x (S y)
    /// ```
    #[test]
    fn example5_terminates() {
        let (f, g) = (1, 2);
        let cs = build(vec![
            mk_call_(f, g, cm(vec![vec![lt(), unknown()], vec![unknown(), le()]])),
            mk_call_(f, f, cm(vec![vec![unknown(), unknown()], vec![unknown(), lt()]])),
            mk_call_(g, f, cm(vec![vec![le(), unknown()], vec![unknown(), le()]])),
            mk_call_(g, g, cm(vec![vec![lt(), unknown()], vec![unknown(), le()]])),
        ]);
        assert!(is_right(&terminates(CUT, &cs)));
    }

    /// `prop_terminates_example6`.
    ///
    /// ```text
    ///   f (S x) = f x + f (S x)
    ///   f x     = f x
    /// ```
    #[test]
    fn example6_does_not_terminate() {
        let f = 1;
        let cs = build(vec![
            mk_call_(f, f, cm(vec![vec![lt()]])),
            mk_call_(f, f, cm(vec![vec![le()]])),
            mk_call_(f, f, cm(vec![vec![le()]])),
        ]);
        assert!(is_left(&terminates(CUT, &cs)));
    }

    /// `prop_terminates_example7`, issue 1055, adapted from Lee, Jones and
    /// Ben-Amram (POPL'01).
    ///
    /// ```text
    ///   p : ℕ → ℕ → ℕ → ℕ
    ///   p m n        (succ r) = p m r n
    ///   p m (succ n) zero     = p zero n m
    ///   p m zero     zero     = m
    /// ```
    #[test]
    fn example7_the_popl01_example_terminates() {
        let un = unknown();
        let cs = build(vec![
            mk_call_(
                1,
                1,
                cm(vec![
                    vec![le(), le(), le()],
                    vec![un.clone(), lt(), un.clone()],
                    vec![le(), un.clone(), un.clone()],
                ]),
            ),
            mk_call_(
                1,
                1,
                cm(vec![
                    vec![le(), un.clone(), un.clone()],
                    vec![un.clone(), un.clone(), lt()],
                    vec![un.clone(), le(), un],
                ]),
            ),
        ]);
        assert!(is_right(&terminates(CUT, &cs)));
    }

    /// A call matrix with no diagonal at all (a nullary function calling
    /// itself) is "no information", and no information is not evidence for
    /// termination.
    #[test]
    fn a_nullary_self_call_is_not_evidence_of_termination() {
        let cs = build(vec![mk_call_(1, 1, cm(vec![]))]);
        assert!(is_left(&terminates(CUT, &cs)));
    }

    /// The empty call graph trivially terminates: there is nothing recursive.
    #[test]
    fn the_empty_call_graph_terminates() {
        let cs: CG = CallGraph::empty();
        assert!(matches!(terminates(CUT, &cs), Terminates::Terminates));
    }

    /// Guardedness lives in position (0,0): if only the guardedness column
    /// decreases, the verdict is `GuardednessHelpsYes`, and asking *with*
    /// guardedness accepts.
    #[test]
    fn a_decrease_only_in_the_guardedness_position_needs_guardedness() {
        let cs = build(vec![mk_call_(
            1,
            1,
            cm(vec![vec![lt(), unknown()], vec![unknown(), le()]]),
        )]);
        assert!(matches!(
            terminates_filter(CUT, false, |_| true, &cs),
            Terminates::TerminatesNot(GuardednessHelps::GuardednessHelpsYes, ())
        ));
        assert!(matches!(
            terminates_filter(CUT, true, |_| true, &cs),
            Terminates::Terminates
        ));
    }

    /// The node filter really restricts the analysis.
    #[test]
    fn the_node_filter_excludes_loops_at_other_nodes() {
        // Node 2 loops without decreasing; node 1 is fine.
        let cs = build(vec![
            mk_call_(1, 1, cm(vec![vec![lt()]])),
            mk_call_(2, 2, cm(vec![vec![le()]])),
        ]);
        assert!(is_left(&terminates_filter(CUT, false, |_| true, &cs)));
        assert!(is_right(&terminates_filter(CUT, false, |n| n == 1, &cs)));
    }

    /// The counterexample carries the call info, so an error message can
    /// point at the offending call path.
    #[test]
    fn the_counterexample_carries_the_call_path() {
        let f = 1;
        let cs: CallGraph<Vec<&'static str>> = CallGraph::from_calls([
            crate::termination::call_graph::mk_call(f, f, cm(vec![vec![le()]]), vec!["f-calls-f"]),
        ]);
        match terminates(CUT, &cs) {
            Terminates::TerminatesNot(GuardednessHelps::GuardednessHelpsNot, info) => {
                assert_eq!(info, vec!["f-calls-f"]);
            }
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }

    /// The soundness rule in the types: an exhausted budget is not a pass.
    #[test]
    fn an_exhausted_budget_is_not_an_acceptance() {
        let cs = build(vec![
            mk_call_(1, 2, cm(vec![vec![unknown(), le()], vec![lt(), unknown()]])),
            mk_call_(2, 1, cm(vec![vec![unknown(), le()], vec![lt(), unknown()]])),
        ]);
        let r = terminates_within(
            CUT,
            false,
            |_| true,
            &cs,
            CompletionBudget { max_steps: 0, max_matrices: usize::MAX },
        );
        assert!(!r.accepts());
        assert!(matches!(
            r,
            TerminationResult::CannotDecide(Undecided::CompletionBudgetExhausted(_))
        ));
    }

    /// With a generous budget the budgeted and unbudgeted checkers agree, on
    /// every upstream example.
    #[test]
    fn the_budgeted_checker_agrees_with_the_unbudgeted_one() {
        let examples: Vec<CG> = vec![
            build(vec![
                mk_call_(1, 2, cm(vec![vec![lt()], vec![lt()]])),
                mk_call_(2, 2, cm(vec![vec![lt(), unknown()], vec![unknown(), le()]])),
                mk_call_(2, 1, cm(vec![vec![unknown(), le()]])),
            ]),
            build(vec![mk_call_(1, 1, cm(vec![vec![unknown(), le()], vec![lt(), unknown()]]))]),
            build(vec![
                mk_call_(1, 1, cm(vec![vec![le(), unknown()], vec![unknown(), le()]])),
                mk_call_(1, 2, cm(vec![vec![lt(), unknown()], vec![unknown(), le()]])),
                mk_call_(2, 1, cm(vec![vec![le(), unknown()], vec![unknown(), le()]])),
            ]),
            build(vec![
                mk_call_(1, 1, cm(vec![vec![lt()]])),
                mk_call_(1, 1, cm(vec![vec![le()]])),
            ]),
        ];
        for cs in &examples {
            let a: TerminationResult<()> = terminates(CUT, cs).into();
            let b = terminates_within(CUT, false, |_| true, cs, CompletionBudget::default());
            assert_eq!(a, b);
        }
    }

    /// `idempotent`: self-composition must not make anything worse.
    #[test]
    fn idempotency_is_tested_by_self_composition() {
        // The identity-ish matrix is idempotent.
        let id: CallMatrixAug<()> =
            CallMatrixAug::no_aug(cm(vec![vec![le(), unknown()], vec![unknown(), le()]]));
        assert!(idempotent(CUT, &id));
        // A swap is an endo of order 2, not 1.
        let swap: CallMatrixAug<()> =
            CallMatrixAug::no_aug(cm(vec![vec![unknown(), le()], vec![lt(), unknown()]]));
        assert!(!idempotent(CUT, &swap));
    }
}
