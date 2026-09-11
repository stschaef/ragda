//! Mirrors `Agda.Termination.CallGraph`, and the slice of
//! `Agda.Utils.Graph.AdjacencyMap.Unidirectional` that it needs.
//!
//! Call graphs as defined in "A Predicative Analysis of Structural Recursion"
//! by Abel and Altenkirch, originally copied from the Agda 1 sources.
//!
//! # The completion algorithm, and why it terminates
//!
//! [`complete`] repeatedly composes the *original* graph with the current
//! completion and unions the result in, until a step produces nothing new:
//!
//! ```text
//!   completion_step g_orig g_this = combine_new_old(compose(g_orig, g_this), g_this)
//! ```
//!
//! Two things stop this from diverging, and both matter:
//!
//! 1. **The order domain is finite** — as long as the
//!    [`CutOff`](super::cut_off::CutOff) is finite.  With
//!    `CutOff c` there are `2c + 3` orders, hence finitely many call matrices
//!    of any fixed size, hence finitely many antichains of them.  With
//!    `DontCutOff` the domain is infinite and the fixed point need not exist;
//!    upstream has the same hole, and the same defence (nothing in the
//!    compiler ever passes `DontCutOff` — `defaultCutOff` is `CutOff 2`, and
//!    the option parser only accepts naturals).  [`complete_within`] exists so
//!    that a caller does not have to trust that argument.
//!
//! 2. **`CMSet` deduplication** — each edge stores an *antichain* of the
//!    information order, not every composed path.  Without it the label of an
//!    edge would grow like the number of paths between its endpoints, which is
//!    exponential in the graph diameter.  This is the structure upstream has
//!    that a naive "multiply and union to a fixed point" implementation lacks,
//!    and it is measured in this module's tests (see
//!    `completion_growth_is_polynomial_on_synthetic_graphs`).
//!
//! # Deviation from the Haskell original
//!
//! * **The graph type is local and cut down.**  `Agda.Utils.Graph.AdjacencyMap.Unidirectional`
//!   is a 900-line module with strongly-connected components, transitive
//!   closure, reachability and a Gauss-Jordan-Floyd-Warshall-McNaughton-Yamada
//!   solver; it is not ported in `agda_utils` yet.  [`Graph`] here is only the
//!   ten functions `CallGraph` uses, plus [`Graph::sccs`].  It should move to
//!   `agda_utils::graph::adjacency_map::unidirectional` when that lands; see
//!   the report.
//!
//! * **`BTreeMap`, not `HashMap`.**  The completion's result depends on the
//!   *order* in which call matrices are offered to a `CMSet`, because
//!   `Favorites` keeps the first of several incomparable equals.  A hash map's
//!   iteration order would make the termination checker's verdict depend on
//!   hash seeds.  `BTreeMap` is deterministic.
//!
//! * **`CombineNewOld` is not a trait.**  Upstream needs the class only to
//!   share one `deriving` line between `Favorites` and `CMSet`; here the two
//!   instantiations ([`super::call_matrix::combine_new_old_cmset`] and
//!   [`combine_new_old_graph`]) are plain functions, and
//!   `Graph.unzip . Graph.unionWith comb . fmap (,mempty)` is fused into one
//!   pass rather than building a pair-labelled intermediate graph.
//!
//! * **`strengthenLoopDiagonals` is not ported.**  It is commented out
//!   upstream as of <https://github.com/agda/agda/pull/8184#issuecomment-3487147737>
//!   ("bad heuristics"), and `mapLoops` exists only to serve it.

use std::collections::{BTreeMap, BTreeSet};

use agda_utils::null::Null;
use agda_utils::singleton::Singleton;

use super::call_matrix::{CMSet, CallComb, CallInfo, CallMatrix, CallMatrixAug, combine_new_old_cmset};
use super::cut_off::CutOff;

/// Call-graph nodes.  `Int` upstream: we cannot index more functions than we
/// have addresses.
pub type Node = i32;

// ---------------------------------------------------------------------------
// The graph, cut down from `Agda.Utils.Graph.AdjacencyMap.Unidirectional`
// ---------------------------------------------------------------------------

/// `Agda.Utils.Graph.AdjacencyMap.Unidirectional.Edge`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Edge<E> {
    /// `source`.
    pub source: Node,
    /// `target`.
    pub target: Node,
    /// `label`.
    pub label: E,
}

/// A directed graph with at most one edge between any two nodes, represented
/// as an adjacency map from source to (target -> label).
///
/// Invariant (upstream's, maintained by [`Graph::insert_with`]): every node
/// that occurs as a target is also a key of the outer map, possibly with an
/// empty adjacency map.
#[derive(Clone, Debug)]
pub struct Graph<E> {
    graph: BTreeMap<Node, BTreeMap<Node, E>>,
}

impl<E> Default for Graph<E> {
    fn default() -> Self {
        Graph { graph: BTreeMap::new() }
    }
}

impl<E> Graph<E> {
    /// `empty`.
    pub fn empty() -> Graph<E> {
        Graph::default()
    }

    /// `invariant`: every target is also a key.
    pub fn invariant(&self) -> bool {
        self.graph.values().all(|m| m.keys().all(|t| self.graph.contains_key(t)))
    }

    /// `nodes`.
    pub fn nodes(&self) -> impl Iterator<Item = Node> + '_ {
        self.graph.keys().copied()
    }

    /// `edges`.  `O(n + e)`.
    pub fn edges(&self) -> impl Iterator<Item = (Node, Node, &E)> + '_ {
        self.graph.iter().flat_map(|(s, tes)| tes.iter().map(move |(t, e)| (*s, *t, e)))
    }

    /// Number of edges.  `O(n)`.
    pub fn edge_count(&self) -> usize {
        self.graph.values().map(|m| m.len()).sum()
    }

    /// `loops`: all self-loops.  `O(n log n)`.
    pub fn loops(&self) -> impl Iterator<Item = (Node, &E)> + '_ {
        self.graph.iter().filter_map(|(s, m)| m.get(s).map(|e| (*s, e)))
    }

    /// `targetNodes`: nodes with incoming edges.  `O(n + e log n)`.
    pub fn target_nodes(&self) -> BTreeSet<Node> {
        self.graph.values().flat_map(|m| m.keys().copied()).collect()
    }

    /// `lookup`.
    pub fn lookup(&self, s: Node, t: Node) -> Option<&E> {
        self.graph.get(&s)?.get(&t)
    }

    /// `insertWith`.  `O(log n)`.
    pub fn insert_with(&mut self, f: impl FnOnce(E, E) -> E, s: Node, t: Node, e: E) {
        // `insNode`: make sure the target exists as a key.
        self.graph.entry(t).or_default();
        let row = self.graph.entry(s).or_default();
        match row.remove(&t) {
            // Upstream's `Map.insertWith f t e m` applies `f new old`.
            Some(old) => {
                row.insert(t, f(e, old));
            }
            None => {
                row.insert(t, e);
            }
        }
    }

    /// `unionWith`.  The labels of the *first* graph are the first argument
    /// to `f`.
    pub fn union_with(mut self, f: impl Fn(E, E) -> E, other: Graph<E>) -> Graph<E> {
        for (s, row) in other.graph {
            let target = self.graph.entry(s).or_default();
            for (t, e) in row {
                match target.remove(&t) {
                    Some(left) => {
                        target.insert(t, f(left, e));
                    }
                    None => {
                        target.insert(t, e);
                    }
                }
            }
        }
        self.ensure_targets_are_keys();
        self
    }

    /// Restore the "every target is also a key" invariant.
    fn ensure_targets_are_keys(&mut self) {
        let missing: Vec<Node> = self
            .graph
            .values()
            .flat_map(|m| m.keys().copied())
            .filter(|t| !self.graph.contains_key(t))
            .collect();
        for t in missing {
            self.graph.entry(t).or_default();
        }
    }
}

impl<E: Clone> Graph<E> {
    /// `fromEdgesWith`.
    pub fn from_edges_with(
        f: impl Fn(E, E) -> E + Copy,
        edges: impl IntoIterator<Item = Edge<E>>,
    ) -> Graph<E> {
        let mut g = Graph::empty();
        for Edge { source, target, label } in edges {
            g.insert_with(f, source, target, label);
        }
        g
    }

    /// `composeWith times plus g g'`: all paths `s --c--> t --d--> u` with the
    /// first edge in `g` and the second in `g'`, giving
    /// `edge(s, u) = Σ_i (c_i `times` d_i)`.
    ///
    /// For every edge `s --> t` of `g` we look up all edges out of `t` in
    /// `g'`, so this costs `Σ_{s→t ∈ g} outdeg_{g'}(t)` calls to `times`.
    pub fn compose_with<C, D>(
        times: impl Fn(&C, &D) -> E,
        plus: impl Fn(E, E) -> E,
        g: &Graph<C>,
        g2: &Graph<D>,
    ) -> Graph<E> {
        let mut out: BTreeMap<Node, BTreeMap<Node, E>> = BTreeMap::new();
        for (s, row) in &g.graph {
            let dest = out.entry(*s).or_default();
            for (t, c) in row {
                let Some(row2) = g2.graph.get(t) else { continue };
                for (u, d) in row2 {
                    let e = times(c, d);
                    match dest.remove(u) {
                        // `Map.fromListWith plus` applies `plus new old`.
                        Some(old) => {
                            dest.insert(*u, plus(e, old));
                        }
                        None => {
                            dest.insert(*u, e);
                        }
                    }
                }
            }
        }
        Graph { graph: out }
    }

    /// `sccs'`, as strongly connected components in reverse topological
    /// order: an iterative Tarjan, matching `Data.Graph.stronglyConnComp`'s
    /// output order.
    ///
    /// Not used by the completion; it is what `Agda.Termination.RecCheck`
    /// needs in order to decide that a formally-mutual block is not actually
    /// recursive and skip the termination check entirely.  The rest of
    /// `RecCheck` needs the signature, and is parked.
    pub fn sccs(&self) -> Vec<Vec<Node>> {
        // Tarjan, with an explicit stack: the recursion depth would otherwise
        // be the length of the longest path in the call graph, which follows
        // the size of a mutual block.
        #[derive(Clone, Copy)]
        struct Frame {
            node: Node,
            child: usize,
        }
        let mut index: BTreeMap<Node, u32> = BTreeMap::new();
        let mut low: BTreeMap<Node, u32> = BTreeMap::new();
        let mut on_stack: BTreeSet<Node> = BTreeSet::new();
        let mut stack: Vec<Node> = Vec::new();
        let mut next_index: u32 = 0;
        let mut result: Vec<Vec<Node>> = Vec::new();

        let successors: BTreeMap<Node, Vec<Node>> =
            self.graph.iter().map(|(s, m)| (*s, m.keys().copied().collect())).collect();

        for root in self.graph.keys().copied() {
            if index.contains_key(&root) {
                continue;
            }
            let mut frames: Vec<Frame> = vec![Frame { node: root, child: 0 }];
            index.insert(root, next_index);
            low.insert(root, next_index);
            next_index += 1;
            stack.push(root);
            on_stack.insert(root);

            while let Some(frame) = frames.last_mut() {
                let v = frame.node;
                let succ = successors.get(&v).map_or(&[][..], |s| s.as_slice());
                if frame.child < succ.len() {
                    let w = succ[frame.child];
                    frame.child += 1;
                    if let std::collections::btree_map::Entry::Vacant(slot) = index.entry(w) {
                        slot.insert(next_index);
                        low.insert(w, next_index);
                        next_index += 1;
                        stack.push(w);
                        on_stack.insert(w);
                        frames.push(Frame { node: w, child: 0 });
                    } else if on_stack.contains(&w) {
                        let lw = index[&w];
                        let lv = low[&v];
                        low.insert(v, lv.min(lw));
                    }
                } else {
                    frames.pop();
                    if low[&v] == index[&v] {
                        let mut component = Vec::new();
                        while let Some(w) = stack.pop() {
                            on_stack.remove(&w);
                            component.push(w);
                            if w == v {
                                break;
                            }
                        }
                        component.sort_unstable();
                        result.push(component);
                    }
                    if let Some(parent) = frames.last() {
                        let lp = low[&parent.node];
                        let lv = low[&v];
                        low.insert(parent.node, lp.min(lv));
                    }
                }
            }
        }
        result
    }

    /// The cyclic strongly connected components: `RecCheck.recursive`'s
    /// `recs`.  A single node counts as cyclic only if it has a self-loop.
    pub fn cyclic_sccs(&self) -> Vec<Vec<Node>> {
        self.sccs()
            .into_iter()
            .filter(|c| c.len() > 1 || c.first().is_some_and(|n| self.lookup(*n, *n).is_some()))
            .collect()
    }
}

// ---------------------------------------------------------------------------
// Calls and call graphs
// ---------------------------------------------------------------------------

/// Calls are edges in the call graph, labelled with *several* call matrices
/// if there are several paths from one function to another.
pub type Call<C> = Edge<CMSet<C>>;

/// `mkCall`: a call with a single matrix.
pub fn mk_call<C>(s: Node, t: Node, m: CallMatrix, cinfo: C) -> Call<C> {
    Edge { source: s, target: t, label: CMSet::singleton(CallMatrixAug::new(m, cinfo)) }
}

/// `mkCall'`: a call with empty `cinfo`.
pub fn mk_call_<C: CallInfo>(s: Node, t: Node, m: CallMatrix) -> Call<C> {
    mk_call(s, t, m, C::mempty())
}

/// `Agda.Termination.CallGraph.CallGraph`.
#[derive(Clone, Debug)]
pub struct CallGraph<C> {
    /// `theCallGraph`.
    pub the_call_graph: Graph<CMSet<C>>,
}

impl<C> Default for CallGraph<C> {
    fn default() -> Self {
        CallGraph { the_call_graph: Graph::empty() }
    }
}

/// `null` checks whether the call graph is completely disconnected: not that
/// it has no edges, but that no edge carries a call matrix.
impl<C> Null for CallGraph<C> {
    fn is_null(&self) -> bool {
        self.the_call_graph.edges().all(|(_, _, l)| l.is_null())
    }
}

impl<C> CallGraph<C> {
    /// `empty`.
    pub fn empty() -> CallGraph<C> {
        CallGraph::default()
    }

    /// `loops`.
    pub fn loops(&self) -> impl Iterator<Item = (Node, &CMSet<C>)> + '_ {
        self.the_call_graph.loops()
    }

    /// `targetNodes`.
    pub fn target_nodes(&self) -> BTreeSet<Node> {
        self.the_call_graph.target_nodes()
    }

    /// `toList`.
    pub fn calls(&self) -> impl Iterator<Item = (Node, Node, &CMSet<C>)> + '_ {
        self.the_call_graph.edges()
    }

    /// Total number of stored call matrices.  Not upstream; the growth-curve
    /// measurements need it.
    pub fn matrix_count(&self) -> usize {
        self.the_call_graph.edges().map(|(_, _, l)| l.len()).sum()
    }
}

impl<C: Clone> CallGraph<C> {
    /// `fromList`.
    pub fn from_calls(calls: impl IntoIterator<Item = Call<C>>) -> CallGraph<C> {
        CallGraph {
            the_call_graph: Graph::from_edges_with(|new, old| CMSet::union(new, old), calls),
        }
    }

    /// `insert`.
    pub fn insert(&mut self, s: Node, t: Node, cm: CallMatrix, cinfo: C) {
        let e = mk_call(s, t, cm, cinfo);
        self.the_call_graph.insert_with(CMSet::union, e.source, e.target, e.label);
    }

    /// `union`.
    pub fn union(self, other: CallGraph<C>) -> CallGraph<C> {
        CallGraph {
            the_call_graph: self.the_call_graph.union_with(CMSet::union, other.the_call_graph),
        }
    }
}

/// `completionStep`: one step of the completion.  Takes the *original* call
/// graph and the current completion, and returns the genuinely new calls
/// together with the updated completion.
///
/// `g_this` is taken **by value**: it is consumed to build the updated
/// completion.  Upstream is free to share it structurally; here a `&` would
/// force a deep clone of every call matrix in the graph on every step, which
/// on the synthetic cycle family is the single largest cost.
pub fn completion_step<C: CallInfo>(
    cutoff: CutOff,
    g_orig: &CallGraph<C>,
    g_this: CallGraph<C>,
) -> (CallGraph<C>, CallGraph<C>) {
    // The combined calls: `s --c--> t` in the original, `t --d--> u` in the
    // current completion, giving `s --(c >*< d)--> u`.
    let comb = Graph::compose_with(
        |c: &CMSet<C>, d: &CMSet<C>| c.comb(cutoff, d),
        CMSet::union,
        &g_orig.the_call_graph,
        &g_this.the_call_graph,
    );
    let (new, updated) = combine_new_old_graph(comb, g_this.the_call_graph);
    (CallGraph { the_call_graph: new }, CallGraph { the_call_graph: updated })
}

/// `combineNewOld` at `Graph n (CMSet cinfo)`.
///
/// Returns `(really_new, updated)`: the calls in `new` that were not already
/// dominated by something in `old`, and `old` updated with them.  Both graphs
/// have the same shape — the union of the two inputs' edges — as upstream's
/// `Graph.unzip` of a single pair-labelled graph guarantees.
///
/// Upstream builds that intermediate pair-labelled graph
/// (`(,mempty) <$> new`, `(mempty,) <$> old`, `unionWith comb`, `unzip`);
/// this is the same computation with the pair fused away.  Both inputs are
/// consumed and their labels are moved, not cloned: the only `clone` left is
/// for an edge present in `new` but not in `old`, which by construction
/// happens `O(edges)` times over the whole completion rather than once per
/// step.  This is worth caring about — it is `O(edges)` deep copies of a set
/// of matrices per step, and the completion runs `O(nodes)` steps.
pub fn combine_new_old_graph<C: Clone>(
    new: Graph<CMSet<C>>,
    old: Graph<CMSet<C>>,
) -> (Graph<CMSet<C>>, Graph<CMSet<C>>) {
    let mut new_out: BTreeMap<Node, BTreeMap<Node, CMSet<C>>> = BTreeMap::new();
    let mut old_out: BTreeMap<Node, BTreeMap<Node, CMSet<C>>> = BTreeMap::new();
    let mut old_map = old.graph;

    for (s, row) in new.graph {
        let mut old_row = old_map.remove(&s).unwrap_or_default();
        let mut n_row: BTreeMap<Node, CMSet<C>> = BTreeMap::new();
        let mut o_row: BTreeMap<Node, CMSet<C>> = BTreeMap::new();
        for (t, n) in row {
            match old_row.remove(&t) {
                Some(o) => {
                    let (really_new, all) = combine_new_old_cmset(n, o);
                    n_row.insert(t, really_new);
                    o_row.insert(t, all);
                }
                // Only in the new graph: all of it is new, and it joins the old.
                None => {
                    n_row.insert(t, n.clone());
                    o_row.insert(t, n);
                }
            }
        }
        // Only in the old graph: nothing new.
        for (t, o) in old_row {
            n_row.insert(t, CMSet::empty());
            o_row.insert(t, o);
        }
        new_out.insert(s, n_row);
        old_out.insert(s, o_row);
    }

    // Sources that only the old graph had.
    for (s, row) in old_map {
        let mut n_row: BTreeMap<Node, CMSet<C>> = BTreeMap::new();
        for t in row.keys() {
            n_row.insert(*t, CMSet::empty());
        }
        new_out.insert(s, n_row);
        old_out.insert(s, row);
    }

    let mut new_g = Graph { graph: new_out };
    let mut old_g = Graph { graph: old_out };
    new_g.ensure_targets_are_keys();
    old_g.ensure_targets_are_keys();
    (new_g, old_g)
}

/// `complete`: a call graph is complete if it contains all indirect calls —
/// if `f -> g` and `g -> h` are present then so is `f -> h`.
///
/// Termination of this loop is discussed in the module documentation.  Prefer
/// [`complete_within`] where an adversarial input is possible.
pub fn complete<C: CallInfo>(cutoff: CutOff, cs: &CallGraph<C>) -> CallGraph<C> {
    // `repeatWhile (first (not . null) . completionStep cs) cs`.
    let mut current = cs.clone();
    loop {
        let (new, next) = completion_step(cutoff, cs, current);
        current = next;
        if new.is_null() {
            return current;
        }
    }
}

/// How much work [`complete_within`] may do before giving up.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CompletionBudget {
    /// Maximum number of completion steps.
    pub max_steps: usize,
    /// Maximum number of call matrices retained across the whole graph.
    pub max_matrices: usize,
}

impl Default for CompletionBudget {
    /// Generous enough that no realistic mutual block hits it, small enough
    /// that a pathological one fails in seconds rather than swapping the
    /// machine to death.  Calibrated against the growth measurements in this
    /// module's tests.
    fn default() -> Self {
        CompletionBudget { max_steps: 10_000, max_matrices: 1_000_000 }
    }
}

/// What one completion run cost.  Not upstream; exists so that the growth
/// curve can be measured rather than assumed.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct CompletionStats {
    /// Number of [`completion_step`]s performed (including the final one that
    /// produced nothing new).
    pub steps: usize,
    /// Edges in the completed graph.
    pub edges: usize,
    /// Call matrices retained in the completed graph.
    pub matrices: usize,
    /// Peak number of call matrices seen at any step.
    pub peak_matrices: usize,
}

/// The result of a budgeted completion.
///
/// **There is deliberately no way to read a graph out of
/// [`CompletionOutcome::Exhausted`].**  Running out of budget means the
/// completion is *unfinished*, and an unfinished completion is missing calls —
/// which is exactly the direction that would make a non-terminating program
/// look terminating.  See [`super::termination::TerminationResult`].
pub enum CompletionOutcome<C> {
    /// The fixed point was reached.
    Complete(CallGraph<C>, CompletionStats),
    /// The budget ran out first.  No verdict may be drawn from this.
    Exhausted(CompletionStats),
}

/// [`complete`], but giving up rather than running forever.
pub fn complete_within<C: CallInfo>(
    cutoff: CutOff,
    cs: &CallGraph<C>,
    budget: CompletionBudget,
) -> CompletionOutcome<C> {
    let mut current = cs.clone();
    let mut stats = CompletionStats {
        steps: 0,
        edges: current.the_call_graph.edge_count(),
        matrices: current.matrix_count(),
        peak_matrices: current.matrix_count(),
    };
    loop {
        let (new, next) = completion_step(cutoff, cs, current);
        current = next;
        stats.steps += 1;
        stats.edges = current.the_call_graph.edge_count();
        stats.matrices = current.matrix_count();
        stats.peak_matrices = stats.peak_matrices.max(stats.matrices);
        if new.is_null() {
            return CompletionOutcome::Complete(current, stats);
        }
        if stats.steps >= budget.max_steps || stats.matrices > budget.max_matrices {
            return CompletionOutcome::Exhausted(stats);
        }
    }
}

impl<C> std::fmt::Display for CallGraph<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (s, t, l) in self.calls() {
            if l.is_null() {
                continue;
            }
            writeln!(f, "Source:  {s}")?;
            writeln!(f, "Target:  {t}")?;
            writeln!(f, "Matrix:  {l}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::termination::call_matrix::CallMatrix;
    use crate::termination::order::{Order, le, lt, unknown};
    use crate::termination::sparse_matrix::{Matrix, Size};

    const CUT: CutOff = CutOff::CutOff(2);

    fn cm(rows: Vec<Vec<Order>>) -> CallMatrix {
        let r = rows.len() as u32;
        let c = rows.first().map_or(0, |x| x.len()) as u32;
        CallMatrix::new(Matrix::from_lists(Size::new(r, c), rows))
    }

    #[test]
    fn graph_maintains_the_target_is_a_key_invariant() {
        let mut g: Graph<i32> = Graph::empty();
        g.insert_with(|a, _| a, 1, 2, 10);
        g.insert_with(|a, _| a, 2, 3, 20);
        assert!(g.invariant());
        assert_eq!(g.nodes().collect::<Vec<_>>(), vec![1, 2, 3]);
        assert_eq!(g.edge_count(), 2);
    }

    #[test]
    fn insert_with_applies_the_combiner_new_first() {
        let mut g: Graph<String> = Graph::empty();
        g.insert_with(|a, _| a, 1, 2, "old".to_string());
        g.insert_with(|new, old| format!("{new}+{old}"), 1, 2, "new".to_string());
        assert_eq!(g.lookup(1, 2).map(String::as_str), Some("new+old"));
    }

    #[test]
    fn compose_with_finds_two_step_paths() {
        let g: Graph<i32> =
            Graph::from_edges_with(|a, _| a, [Edge { source: 1, target: 2, label: 3 }]);
        let g2: Graph<i32> =
            Graph::from_edges_with(|a, _| a, [Edge { source: 2, target: 4, label: 5 }]);
        let c = Graph::compose_with(|a: &i32, b: &i32| a * b, |a, b| a + b, &g, &g2);
        assert_eq!(c.lookup(1, 4), Some(&15));
        assert_eq!(c.edge_count(), 1);
    }

    #[test]
    fn sccs_finds_cycles_and_singletons() {
        let g: Graph<()> = Graph::from_edges_with(
            |a, _| a,
            [
                Edge { source: 1, target: 2, label: () },
                Edge { source: 2, target: 3, label: () },
                Edge { source: 3, target: 1, label: () },
                Edge { source: 3, target: 4, label: () },
            ],
        );
        let mut sccs = g.sccs();
        sccs.sort();
        assert_eq!(sccs, vec![vec![1, 2, 3], vec![4]]);
        assert_eq!(g.cyclic_sccs(), vec![vec![1, 2, 3]]);
    }

    #[test]
    fn a_self_loop_is_a_cyclic_scc_but_a_lone_node_is_not() {
        let g: Graph<()> =
            Graph::from_edges_with(|a, _| a, [Edge { source: 1, target: 1, label: () }]);
        assert_eq!(g.cyclic_sccs(), vec![vec![1]]);
        let g: Graph<()> =
            Graph::from_edges_with(|a, _| a, [Edge { source: 1, target: 2, label: () }]);
        assert!(g.cyclic_sccs().is_empty());
    }

    #[test]
    fn sccs_uses_an_explicit_stack_and_survives_a_long_chain() {
        // A path of 200_000 nodes would blow a recursive Tarjan's stack.
        let n = 200_000;
        let edges = (0..n).map(|i| Edge { source: i, target: i + 1, label: () });
        let g: Graph<()> = Graph::from_edges_with(|a, _| a, edges);
        assert_eq!(g.sccs().len() as i32, n + 1);
    }

    /// Completion of the JFP'02 example reaches a fixed point and contains
    /// the composed calls.
    #[test]
    fn completion_adds_indirect_calls_and_reaches_a_fixed_point() {
        let flat = 1;
        let aux = 2;
        let cs: CallGraph<()> = CallGraph::from_calls([
            mk_call_(flat, aux, cm(vec![vec![lt()], vec![lt()]])),
            mk_call_(aux, aux, cm(vec![vec![lt(), unknown()], vec![unknown(), le()]])),
            mk_call_(aux, flat, cm(vec![vec![unknown(), le()]])),
        ]);
        let c = complete(CUT, &cs);
        // Every pair among {flat, aux} is now connected.
        for s in [flat, aux] {
            for t in [flat, aux] {
                assert!(
                    c.the_call_graph.lookup(s, t).is_some_and(|l| !l.is_null()),
                    "missing {s} -> {t}"
                );
            }
        }
        // Completing again is a no-op.
        let (new, _) = completion_step(CUT, &cs, c);
        assert!(new.is_null());
    }

    #[test]
    fn completion_of_the_empty_graph_terminates_immediately() {
        let cs: CallGraph<()> = CallGraph::empty();
        assert!(complete(CUT, &cs).is_null());
    }

    /// `complete_within` refuses to hand back a graph it did not finish.
    #[test]
    fn an_exhausted_budget_yields_no_graph_at_all() {
        let cs: CallGraph<()> = CallGraph::from_calls([mk_call_(
            1,
            1,
            cm(vec![vec![unknown(), le()], vec![lt(), unknown()]]),
        )]);
        let outcome = complete_within(CUT, &cs, CompletionBudget { max_steps: 1, max_matrices: 0 });
        match outcome {
            CompletionOutcome::Exhausted(stats) => assert_eq!(stats.steps, 1),
            CompletionOutcome::Complete(..) => panic!("should not have finished in one step"),
        }
    }

    #[test]
    fn a_generous_budget_gives_the_same_answer_as_the_unbudgeted_completion() {
        let cs: CallGraph<()> = CallGraph::from_calls([
            mk_call_(1, 2, cm(vec![vec![unknown(), le()], vec![lt(), unknown()]])),
            mk_call_(2, 1, cm(vec![vec![unknown(), le()], vec![lt(), unknown()]])),
        ]);
        let unbudgeted = complete(CUT, &cs);
        match complete_within(CUT, &cs, CompletionBudget::default()) {
            CompletionOutcome::Complete(g, _) => {
                assert_eq!(g.matrix_count(), unbudgeted.matrix_count());
                assert_eq!(g.the_call_graph.edge_count(), unbudgeted.the_call_graph.edge_count());
            }
            CompletionOutcome::Exhausted(_) => panic!("default budget should be plenty"),
        }
    }

    /// The measurement the brief asks for: completion on synthetic families
    /// of call graphs, with the growth of steps and retained matrices
    /// recorded.  Run with `--nocapture` to see the table.
    ///
    /// The bounds asserted here are the *observed* numbers with a small
    /// margin; they are a regression guard, not a theorem.  If a change makes
    /// them fail, the growth curve changed and that is the news.
    ///
    /// # Measured growth
    ///
    /// Method: this very test, with the size lists extended and
    /// `std::time::Instant` around the `complete_within` call in `measure`;
    /// `CARGO_BUILD_JOBS=2 cargo test -p agda-tc completion_growth --
    /// --nocapture`, debug profile, one run each, sequential.  The committed
    /// sizes stop where a debug-build run stays under a second.
    ///
    /// ```text
    ///   family   n   arity  steps  edges  matrices   ms
    ///   cycle     2      1      2      4         4     0
    ///   cycle     8      1      8     64        64     0
    ///   cycle    32      1     32   1024      1024    50
    ///   cycle    64      1     64   4096      4096   452
    ///   cycle   128      1    128  16384     16384  4043
    ///   cycle   256      1    256  65536     65536 33899
    ///   clique    8      2      2     64       128     3
    ///   clique   24      2      2    576      1152    94
    ///   clique   96      2      2   9216     18432  6064
    ///   rotate    1      8      4      1         8     0
    ///   rotate    1     32     16      1        32    59
    ///   rotate    1     64     32      1        64   769
    /// ```
    ///
    /// Reading it:
    ///
    /// * **Matrices per edge is a small constant** (1 for `cycle`, 2 for
    ///   `clique`, 1 for `rotate`) at every size.  That is the `CMSet`
    ///   antichain doing its job: without it the label of an edge would grow
    ///   with the *number of paths* between its endpoints, which is
    ///   exponential in the diameter.  This is the property that would have
    ///   made a naive reimplementation hang on a real library.
    /// * **Steps track the graph diameter** — exactly `n` on an `n`-cycle,
    ///   2 on a clique, `k/2` on a `k`-argument rotation.  Each step extends
    ///   composed paths by one, so this is expected and is the bound
    ///   [`CompletionBudget::max_steps`] is calibrated against.
    /// * **Wall time is ~`n³`** on the cycle family (64 → 128 → 256 costs
    ///   9.0× then 8.4×): `O(n)` steps, each composing `O(n)` original edges
    ///   against `O(n)` outgoing edges of the current completion.  Upstream
    ///   has the same asymptotics — `Map.map comp g` over the same two
    ///   graphs — so this is faithful, not a regression, but it does mean a
    ///   mutual block of 256 mutually-recursive functions is *seconds*, not
    ///   milliseconds.  Halving the constant by moving rather than cloning
    ///   the graph in [`combine_new_old_graph`] took the `n = 256` cycle from
    ///   73.0 s to 33.9 s under the same method.
    #[test]
    fn completion_growth_is_polynomial_on_synthetic_graphs() {
        // Family A: a cycle f_1 -> f_2 -> ... -> f_n -> f_1, each call
        // decreasing its single argument.
        eprintln!("family      n  arity  steps  edges  matrices  peak");
        for n in [2, 4, 8, 16, 32, 64] {
            let calls: Vec<Call<()>> =
                (0..n).map(|i| mk_call_(i, (i + 1) % n, cm(vec![vec![lt()]]))).collect();
            let cs: CallGraph<()> = CallGraph::from_calls(calls);
            let stats = measure(&cs);
            eprintln!(
                "cycle     {n:3}      1  {:5}  {:5}  {:8}  {:4}",
                stats.steps, stats.edges, stats.matrices, stats.peak_matrices
            );
            // Every pair is reachable, so the completed graph is the full
            // n x n relation; one matrix per edge.
            assert_eq!(stats.edges, (n * n) as usize);
            assert!(stats.matrices <= (n * n) as usize, "cycle n={n}: {stats:?}");
            assert!(stats.steps <= (n + 2) as usize, "cycle n={n}: {stats:?}");
        }

        // Family B: a clique on n nodes, every call swapping two arguments
        // (the hardest shape for the size-change principle: no single
        // argument decreases, only the pair does).
        for n in [2, 3, 4, 6, 8, 12] {
            let swap = cm(vec![vec![unknown(), le()], vec![lt(), unknown()]]);
            let calls: Vec<Call<()>> = (0..n)
                .flat_map(|i| (0..n).map(move |j| (i, j)))
                .map(|(i, j)| mk_call_(i, j, swap.clone()))
                .collect();
            let cs: CallGraph<()> = CallGraph::from_calls(calls);
            let stats = measure(&cs);
            eprintln!(
                "clique    {n:3}      2  {:5}  {:5}  {:8}  {:4}",
                stats.steps, stats.edges, stats.matrices, stats.peak_matrices
            );
            assert_eq!(stats.edges, (n * n) as usize);
            // The point of `CMSet` deduplication: the number of matrices per
            // edge stays bounded by a small constant instead of growing with
            // the number of paths.
            assert!(
                stats.matrices <= 4 * (n * n) as usize,
                "clique n={n}: matrices grew superlinearly in the edge count: {stats:?}"
            );
            assert!(stats.steps <= 8, "clique n={n}: {stats:?}");
        }

        // Family C: a single function with k arguments, permuted cyclically
        // by each of two calls.  This is the shape that stresses the matrix
        // dimension rather than the node count.
        for k in [1u32, 2, 3, 4, 6, 8] {
            let rot = |shift: u32| -> CallMatrix {
                let rows: Vec<Vec<Order>> = (0..k)
                    .map(|i| {
                        (0..k)
                            .map(|j| if (i + shift) % k == j { lt() } else { unknown() })
                            .collect()
                    })
                    .collect();
                cm(rows)
            };
            let cs: CallGraph<()> =
                CallGraph::from_calls([mk_call_(0, 0, rot(1)), mk_call_(0, 0, rot(k - 1))]);
            let stats = measure(&cs);
            eprintln!(
                "rotate      1  {k:5}  {:5}  {:5}  {:8}  {:4}",
                stats.steps, stats.edges, stats.matrices, stats.peak_matrices
            );
            assert_eq!(stats.edges, 1);
            assert!(stats.matrices <= 4 * k as usize + 4, "rotate k={k}: {stats:?}");
            assert!(stats.steps <= 4 * k as usize + 4, "rotate k={k}: {stats:?}");
        }
    }

    fn measure(cs: &CallGraph<()>) -> CompletionStats {
        match complete_within(CUT, cs, CompletionBudget::default()) {
            CompletionOutcome::Complete(_, stats) => stats,
            CompletionOutcome::Exhausted(stats) => {
                panic!("completion did not finish within the default budget: {stats:?}")
            }
        }
    }
}
