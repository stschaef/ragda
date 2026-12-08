//! The occurrence graph and its closure.
//!
//! Mirrors the graph half of
//! `Agda.TypeChecking.Positivity.OccurrenceAnalysis`: the mutable
//! `OccGraph = NodeMap (NodeMap (Edge OccursWhere))`, `addEdgeToGraph`,
//! `stronglyConnComp`, `adjacencyList` and — the part that matters —
//! `transitiveOccurrence`.
//!
//! # Which closure algorithm this is, and why it is not Floyd–Warshall
//!
//! Before upstream PR 8411 the positivity checker built an *immutable*
//! `Agda.Utils.Graph.AdjacencyMap.Unidirectional` graph and took its full
//! all-pairs closure with `gaussJordanFloydWarshallMcNaughtonYamada` — Kleene's
//! algorithm over the `StarSemiRing` of [`Occurrence`], which is Θ(V³) time and
//! Θ(V²) space *whatever* the graph looks like.
//!
//! Current upstream does not do that any more, and neither does this port.
//! `transitiveOccurrence` answers a *single* source/target query with a
//! depth-first search whose state is a pair `(node, occurrence-of-the-path-so-
//! far)`. Because [`Occurrence`] has six inhabitants, the state space is
//! `6·V` and each edge is relaxed at most six times, so one query is
//! **O(V + E)** with a constant of 6 — and the search aborts the instant the
//! accumulated answer reaches [`Occurrence::Mixed`], which is absorbing.
//!
//! The positivity checker issues `arity + 1` queries per definition in the
//! mutual block, so a block of `n` definitions of bounded arity costs
//! `O(n · (V + E))` rather than `O(V³)`. On the synthetic graphs in
//! [`mod@tests`] the measured curve is linear in `V + E`; see
//! `closure_growth_is_linear_not_cubic`.
//!
//! The Θ(V³) algorithm is still here, as
//! [`OccGraph::all_pairs_closure_reference`] — it is the *oracle* the
//! differential tests check the DFS against, not the production path, and it is
//! `#[doc(hidden)]`-adjacent in spirit: never call it from the checker.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream's graph is a mutable `HashTable Node (HashTable Node Edge)` in
//!   `IO`. Here nodes are interned to a dense `u32` index on insertion and the
//!   graph is `Vec<HashMap<NodeIx, Edge<_>>>`. That buys the DFS an
//!   array-indexed `seen` bitset (one byte per node, one bit per
//!   [`Occurrence`]) instead of a hash set of `(Node, Occurrence)` pairs, which
//!   is where upstream spends most of the query.
//! * Upstream's `transitiveOccurrence` is recursive and short-circuits by
//!   throwing an exception. A Rust recursion here would follow the *graph*
//!   depth, which on a real mutual block is thousands of nodes deep, so this is
//!   an explicit-stack worklist and the short circuit is a `return`.
//! * `stronglyConnComp` is [`agda_utils::graph::scc::sccs`], Tarjan's
//!   algorithm with an explicit stack, for the same reason. Upstream calls
//!   `Data.Graph.stronglyConnComp`, which is Kosaraju via `Data.Tree`, and gets
//!   the components in reverse topological order; [`OccGraph::sccs`] produces
//!   the same kind of order, and wraps the components back up as
//!   `Data.Graph.SCC`'s [`Scc::Acyclic`]/[`Scc::Cyclic`].
//!
//! # Why this is not `Agda.Utils.Graph.AdjacencyMap.Unidirectional`
//!
//! [`OccGraph`] looks superficially like the adjacency-map graph in
//! [`agda_utils::graph::adjacency_map::unidirectional`], and it is *not* the
//! same type, upstream or here. Upstream's occurrence graph is
//! `NodeMap (NodeMap (Edge OccursWhere))` — mutable hash tables in `IO`, built
//! by side effect during the syntax traversal — and lives in
//! `Agda.TypeChecking.Positivity.OccurrenceAnalysis`, entirely separately from
//! the immutable `Agda.Utils` graph, which the positivity checker stopped using
//! in PR 8411. The differences are load-bearing, not cosmetic:
//!
//! * this graph interns its nodes to a dense index, which is what makes the
//!   `seen` bitset in [`OccGraph::transitive_occurrence`] an array rather than
//!   a hash set — that is the whole performance argument of the query;
//! * `add_edge` merges with `mergeEdges`, which is `oplus` on `Edge` and keeps
//!   an asymmetrically-chosen witness, not a caller-supplied combining
//!   function;
//! * it carries [`Incompleteness`], which has no meaning for a general graph.
//!
//! What the two genuinely share is the strongly-connected-components search —
//! and upstream shares exactly that too, since both of its graphs delegate to
//! `Data.Graph.stronglyConnComp`. So that, and only that, is factored out into
//! [`agda_utils::graph::scc`].

use std::collections::HashMap;

use agda_utils::SemiRing;
use agda_utils::graph::scc;

use crate::positivity::occurrence::{Edge, Node, Occurrence, OccursPath, OccursWhere, Step};
use crate::syntax_internal::QNameId;

/// A dense index into [`OccGraph`]'s node table.
///
/// Not public: the graph's interface is in terms of [`Node`], and the index is
/// an implementation detail of the adjacency representation.
type NodeIx = u32;

/// `OccGraph`: "the keys in the outer map occur in the keys of the inner map".
///
/// An edge `src -> tgt` means *`src` occurs in `tgt`*, which is the opposite of
/// the reading one might guess; it is upstream's direction and the closure
/// queries below depend on it.
#[derive(Clone, Debug, Default)]
pub struct OccGraph {
    /// `ix -> Node`.
    nodes: Vec<Node>,
    /// `Node -> ix`.
    index: HashMap<Node, NodeIx>,
    /// `ix -> (successor ix -> edge)`.
    succ: Vec<HashMap<NodeIx, Edge<OccursWhere>>>,
    /// Set when the traversal that built this graph met something it did not
    /// understand.  See [`Incompleteness`] and [`OccGraph::note_incomplete`].
    incomplete: Vec<Incompleteness>,
    /// Per mutual definition `d` and part of the source (the definition and
    /// the first step of the path under it), how many occurrences of `d` the
    /// traversal met there.  See [`OccursWhere::ordinal`].
    occurrence_counts: Vec<((QNameId, QNameId, Step), u32)>,
}

/// Why an [`OccGraph`] is not known to be a faithful over-approximation.
///
/// The standing rule is that reporting a datatype strictly positive when it is
/// not admits a proof of `False`, so a graph that is missing edges may not be
/// used to answer "positive".  Every place the traversal cannot follow the
/// syntax records one of these and the decision procedure turns the whole
/// answer into [`super::Positivity::CannotDecide`].
///
/// The traversal *also* adds a [`Occurrence::Mixed`] edge wherever it gives up,
/// so that a caller who ignores this list still cannot be told "positive" by
/// mistake.  Both belts: the flag is the honest answer, the `Mixed` edge is the
/// safety net.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Incompleteness {
    /// A `Term` constructor the traversal does not handle yet.
    UnsupportedTerm(&'static str),
    /// A definition the traversal could not look up.
    MissingDefinition(&'static str),
    /// A reduction or normalisation step the port cannot perform yet.
    ///
    /// Upstream normalises constructor argument telescopes before counting
    /// occurrences (`test/succeed/Bush.agda` needs it).  Without that
    /// normalisation an occurrence can hide behind an unreduced `Def`, so the
    /// answer is not trustworthy.
    NotNormalised(&'static str),
    /// A feature that is simply not ported (cubical path boundaries, sized
    /// types, module copies …).
    Unported(&'static str),
}

impl OccGraph {
    /// An empty graph.
    #[must_use]
    pub fn new() -> OccGraph {
        OccGraph::default()
    }

    /// Intern a node, allocating an index if it is new.
    fn intern(&mut self, n: Node) -> NodeIx {
        if let Some(&i) = self.index.get(&n) {
            return i;
        }
        let i = u32::try_from(self.nodes.len()).expect("occurrence graph exceeded 2^32 nodes");
        self.nodes.push(n);
        self.succ.push(HashMap::new());
        self.index.insert(n, i);
        i
    }

    /// The index of a node that is already present.
    fn lookup(&self, n: Node) -> Option<NodeIx> {
        self.index.get(&n).copied()
    }

    /// `addEdgeToGraph`: insert `src -> tgt`, `mergeEdges`-ing with whatever is
    /// already there.
    ///
    /// Upstream's argument order is `mergeEdges new old`, and
    /// [`Edge::merge`] is *not* symmetric in the witness it keeps, so the order
    /// here is load-bearing.
    pub fn add_edge(&mut self, src: Node, tgt: Node, e: Edge<OccursWhere>) {
        let s = self.intern(src);
        let t = self.intern(tgt);
        match self.succ[s as usize].get(&t) {
            Some(old) => {
                let merged = e.merge(old);
                self.succ[s as usize].insert(t, merged);
            }
            None => {
                self.succ[s as usize].insert(t, e);
            }
        }
    }

    /// Count one more occurrence of `d` in the part of the source `region`
    /// names, and answer its ordinal (from 1).
    pub fn count_occurrence(&mut self, d: QNameId, region: (QNameId, Step)) -> u32 {
        let key = (d, region.0, region.1);
        match self.occurrence_counts.iter_mut().find(|(k, _)| *k == key) {
            Some((_, n)) => {
                *n += 1;
                *n
            }
            None => {
                self.occurrence_counts.push((key, 1));
                1
            }
        }
    }

    /// How many occurrences of `d` [`OccGraph::count_occurrence`] counted in
    /// `region`.
    #[must_use]
    pub fn occurrence_count(&self, d: QNameId, region: (QNameId, Step)) -> u32 {
        let key = (d, region.0, region.1);
        self.occurrence_counts.iter().find(|(k, _)| *k == key).map_or(0, |(_, n)| *n)
    }

    /// [`OccGraph::add_edge`] with no witness worth recording.
    pub fn add_raw_edge(&mut self, src: Node, tgt: Node, occurrence: Occurrence) {
        self.add_edge(
            src,
            tgt,
            Edge::new(
                occurrence,
                OccursWhere::new(Default::default(), OccursPath::Root),
            ),
        );
    }

    /// Record that this graph may be missing edges.  See [`Incompleteness`].
    pub fn note_incomplete(&mut self, why: Incompleteness) {
        if std::env::var_os("RAGDA_POSITIVITY_DEBUG").is_some() {
            eprintln!("positivity: incomplete: {why:?}");
        }
        if !self.incomplete.contains(&why) {
            self.incomplete.push(why);
        }
    }

    /// The reasons this graph is not known to be complete.  Empty means the
    /// traversal understood everything it saw.
    #[must_use]
    pub fn incompleteness(&self) -> &[Incompleteness] {
        &self.incomplete
    }

    /// Is this graph a trustworthy over-approximation of the occurrences?
    #[must_use]
    pub fn is_complete(&self) -> bool {
        self.incomplete.is_empty()
    }

    /// Every node, in insertion order.
    #[must_use]
    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    /// The number of nodes.
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// The number of edges.
    #[must_use]
    pub fn edge_count(&self) -> usize {
        self.succ.iter().map(HashMap::len).sum()
    }

    /// `adjacencyList`.
    ///
    /// Sorted by `(src, tgt)` so the output is deterministic — upstream's is a
    /// hash-table walk and is not, which is why its debug output is only ever
    /// compared after sorting.
    #[must_use]
    pub fn adjacency_list(&self) -> Vec<(Node, Node, Edge<OccursWhere>)> {
        let mut out: Vec<(Node, Node, Edge<OccursWhere>)> = Vec::with_capacity(self.edge_count());
        for (s, tgts) in self.succ.iter().enumerate() {
            for (&t, e) in tgts {
                out.push((self.nodes[s], self.nodes[t as usize], e.clone()));
            }
        }
        out.sort_by_key(|e| (e.0, e.1));
        out
    }

    /// The label on `src -> tgt`, if there is one.
    #[must_use]
    pub fn edge(&self, src: Node, tgt: Node) -> Option<&Edge<OccursWhere>> {
        let s = self.lookup(src)?;
        let t = self.lookup(tgt)?;
        self.succ[s as usize].get(&t)
    }

    /* ---------------------------------------------------------------- */
    /* transitiveOccurrence                                             */
    /* ---------------------------------------------------------------- */

    /// `transitiveOccurrence`: the `oplus` of the `otimes`-product of every
    /// **non-empty** walk from `src` to `tgt`.
    ///
    /// Non-empty is the point: `transitive_occurrence(g, v, v)` is the
    /// occurrence of `v` in itself *going round a cycle*, not the
    /// [`Occurrence::oone`] of the empty walk.  That is exactly the quantity
    /// the positivity checker tests, and getting it wrong in the reflexive
    /// direction would report every datatype strictly positive.
    ///
    /// # Algorithm
    ///
    /// A worklist over states `(node, path)` where `path` is the
    /// `otimes`-product of the walk that reached `node`.  A state is expanded
    /// at most once, so the work is bounded by `6·V` expansions and `6·E`
    /// relaxations.  Whenever the target is reached the path is `oplus`-ed into
    /// the accumulator, and since [`Occurrence::Mixed`] is absorbing for
    /// `oplus` the search returns immediately on reaching it.
    ///
    /// Upstream expands the direct `src -> tgt` edge first, to find a `Mixed`
    /// answer sooner; the stack here is popped LIFO, so that edge is pushed
    /// *last*.
    #[must_use]
    pub fn transitive_occurrence(&self, src: Node, tgt: Node) -> Occurrence {
        self.transitive_occurrence_counted(src, tgt, &mut 0)
    }

    /// [`OccGraph::transitive_occurrence`], also adding to `ops` the number
    /// of semiring products (`otimes`, one per edge relaxed) it computes.
    /// This *is* the query; the count is how the tests pin its complexity
    /// down without a clock (`closure_growth_is_linear_not_cubic`).
    fn transitive_occurrence_counted(&self, src: Node, tgt: Node, ops: &mut u64) -> Occurrence {
        let (Some(s), Some(t)) = (self.lookup(src), self.lookup(tgt)) else {
            // Upstream's `go'` on a node that is not a key of the graph
            // returns the accumulator untouched, i.e. `Unused`.
            return Occurrence::Unused;
        };

        // One byte per node; bit `o as u8` is set when the state `(node, o)`
        // has been expanded.  `Occurrence` has six inhabitants numbered 0..=5,
        // so a `u8` is exactly the right width.
        let mut seen = vec![0u8; self.nodes.len()];
        let mut acc = Occurrence::Unused;
        let mut stack: Vec<(NodeIx, Occurrence)> = Vec::new();

        // Upstream enters through `go'`, not `go`: the start state is *not*
        // marked seen and `src == tgt` is *not* tested for the empty walk.
        // Reproducing that is what makes the reflexive query mean "round a
        // cycle".
        self.push_successors(s, Occurrence::oone(), t, &mut stack, ops);

        while let Some((v, path)) = stack.pop() {
            let bit = 1u8 << (path as u8);
            if seen[v as usize] & bit != 0 {
                continue;
            }
            seen[v as usize] |= bit;

            if v == t {
                acc = path.oplus(&acc);
                if acc == Occurrence::Mixed {
                    // Absorbing: no later contribution can change this.
                    return Occurrence::Mixed;
                }
            }

            self.push_successors(v, path, t, &mut stack, ops);
        }

        acc
    }

    /// Push every `(successor, otimes(path, label))` onto the worklist, with
    /// the direct edge to `tgt` pushed last so that it is popped first.
    fn push_successors(
        &self,
        v: NodeIx,
        path: Occurrence,
        tgt: NodeIx,
        stack: &mut Vec<(NodeIx, Occurrence)>,
        ops: &mut u64,
    ) {
        let tgts = &self.succ[v as usize];
        *ops += tgts.len() as u64;
        for (&w, e) in tgts {
            if w != tgt {
                stack.push((w, path.otimes(&e.occurrence)));
            }
        }
        if let Some(e) = tgts.get(&tgt) {
            stack.push((tgt, path.otimes(&e.occurrence)));
        }
    }

    /* ---------------------------------------------------------------- */
    /* The Θ(V³) oracle                                                 */
    /* ---------------------------------------------------------------- */

    /// `gaussJordanFloydWarshallMcNaughtonYamada`: the full all-pairs closure,
    /// Kleene's algorithm over the [`StarSemiRing`] of [`Occurrence`].
    ///
    /// [`StarSemiRing`]: agda_utils::StarSemiRing
    ///
    /// **Do not call this from the checker.**  It is Θ(V³) time and Θ(V²) space
    /// on every input, which is what the pre-PR-8411 upstream did and what this
    /// port deliberately does not do; it exists so that
    /// [`OccGraph::transitive_occurrence`] can be differentially tested against
    /// a textbook algorithm that was derived independently of it.
    ///
    /// Returns the matrix `m` with `m[i][j]` the `oplus` over all non-empty
    /// walks `i -> j` of the `otimes`-product of the labels.  Note "non-empty":
    /// this is `A⁺`, not `A*`, and the diagonal is the occurrence round a
    /// cycle, never [`Occurrence::oone`].
    ///
    /// Transcribed from `gaussJordanFloydWarshallMcNaughtonYamadaReference`,
    /// including the two details that are easy to get wrong:
    ///
    /// * the update is **simultaneous** — upstream's `step` builds a whole new
    ///   `Array.array`, so every cell of `m'` reads the *pre-pivot* `m`.  An
    ///   in-place Floyd–Warshall is the usual formulation and happens to agree
    ///   here, but the oracle must be the thing upstream wrote, not a thing
    ///   that is equivalent by an argument this port would then be relying on;
    /// * the association is `m[i][k] ⊗ (ostar(m[k][k]) ⊗ m[k][j])`, and
    ///   `ostar(m[k][k])` is hoisted out of the `(i, j)` loop.
    ///
    /// Upstream pivots `k = n, n-1, … 1` (`foldr step initialMatrix [1..n]`);
    /// the order is irrelevant over a closed semiring, and the loop below goes
    /// the other way.
    #[must_use]
    pub fn all_pairs_closure_reference(&self) -> Vec<Vec<Occurrence>> {
        use agda_utils::StarSemiRing;

        let n = self.nodes.len();
        let mut m = vec![vec![Occurrence::ozero(); n]; n];
        for (s, tgts) in self.succ.iter().enumerate() {
            for (&t, e) in tgts {
                // `accumArray oplus ozero`: at most one edge per pair, so this
                // is an assignment in all but the degenerate case.
                m[s][t as usize] = m[s][t as usize].oplus(&e.occurrence);
            }
        }
        for k in 0..n {
            let star = m[k][k].ostar();
            let mut next = vec![vec![Occurrence::ozero(); n]; n];
            for i in 0..n {
                let left = m[i][k].otimes(&star);
                for j in 0..n {
                    next[i][j] = m[i][j].oplus(&left.otimes(&m[k][j]));
                }
            }
            m = next;
        }
        m
    }

    /// The index of a node in the ordering [`OccGraph::nodes`] and
    /// [`OccGraph::all_pairs_closure_reference`] use.
    #[must_use]
    pub fn node_index(&self, n: Node) -> Option<usize> {
        self.lookup(n).map(|i| i as usize)
    }

    /* ---------------------------------------------------------------- */
    /* stronglyConnComp                                                 */
    /* ---------------------------------------------------------------- */

    /// `stronglyConnComp`: the strongly connected components in **reverse
    /// topological order**, which is the order upstream's
    /// `Data.Graph.stronglyConnComp` produces and the order
    /// `checkStrictlyPositive` assumes.
    ///
    /// Upstream first runs `addTargetNodesAsSource`, because
    /// `Data.Graph.stronglyConnComp` needs every target to appear as a key.
    /// Interning makes that automatic here: a node becomes a graph node the
    /// moment it is an endpoint of an edge.
    ///
    /// Tarjan's algorithm, iterative: the recursion depth would otherwise be
    /// the length of the longest simple path.
    #[must_use]
    pub fn sccs(&self) -> Vec<Scc> {
        // Successors are snapshotted, and sorted so that the search — and
        // hence the order of the components — does not depend on the hash
        // map's iteration order.
        let adjacency: Vec<Vec<NodeIx>> = (0..self.nodes.len())
            .map(|v| {
                let mut ws: Vec<NodeIx> = self.succ[v].keys().copied().collect();
                ws.sort_unstable();
                ws
            })
            .collect();

        scc::sccs(&adjacency)
            .into_iter()
            .map(|component| {
                // `scc::sccs` unwinds Tarjan's stack, so the component's root
                // — the node the DFS entered it at — comes last.
                let root = *component.last().expect("a component is never empty");
                let mut nodes: Vec<Node> =
                    component.into_iter().map(|i| self.nodes[i as usize]).collect();
                nodes.reverse();
                // A single node is cyclic only if it has a self-loop.
                let cyclic = nodes.len() > 1 || self.succ[root as usize].contains_key(&root);
                if cyclic { Scc::Cyclic(nodes) } else { Scc::Acyclic(nodes[0]) }
            })
            .collect()
    }

    /// The cyclic components of the graph restricted to its edges whose
    /// occurrence is not [`Occurrence::Unused`], as a component id per node
    /// (`None`: the node is on no cycle).
    ///
    /// This answers exactly what [`OccGraph::transitive_occurrence`] answers
    /// about *reachability*: `transitive_occurrence(a, b) != Unused` iff a
    /// non-empty walk `a -> b` has a non-`Unused` product, and since `Unused`
    /// is the only zero of `otimes` (and `oplus` of non-`Unused` values is
    /// never `Unused`), iff such a walk uses no `Unused` edge.  So `a` and `b`
    /// reach each other iff they share a component here, and `a` reaches
    /// itself iff its component is cyclic.  One Tarjan pass, against one
    /// worklist search per ordered pair of names.
    #[must_use]
    pub fn cyclic_components(&self) -> Vec<Option<u32>> {
        let adjacency: Vec<Vec<NodeIx>> = (0..self.nodes.len())
            .map(|v| {
                let mut ws: Vec<NodeIx> = self.succ[v]
                    .iter()
                    .filter(|(_, e)| e.occurrence != Occurrence::Unused)
                    .map(|(&w, _)| w)
                    .collect();
                ws.sort_unstable();
                ws
            })
            .collect();
        let mut out = vec![None; self.nodes.len()];
        for (k, component) in scc::sccs(&adjacency).into_iter().enumerate() {
            let root = *component.last().expect("a component is never empty");
            let cyclic =
                component.len() > 1 || adjacency[root as usize].binary_search(&root).is_ok();
            if cyclic {
                for v in component {
                    out[v as usize] = Some(k as u32);
                }
            }
        }
        out
    }
}

/// `Data.Graph.SCC`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Scc {
    /// A single node with no edge to itself.
    Acyclic(Node),
    /// A component of two or more nodes, or a single node with a self-loop.
    Cyclic(Vec<Node>),
}

impl Scc {
    /// The nodes of the component.
    #[must_use]
    pub fn nodes(&self) -> Vec<Node> {
        match self {
            Scc::Acyclic(n) => vec![*n],
            Scc::Cyclic(ns) => ns.clone(),
        }
    }
}

#[cfg(test)]
impl OccGraph {
    /// The number of `(node, occurrence)` states the query expands.  Test-only
    /// instrumentation for `the_state_space_is_six_times_the_node_count`; it is
    /// [`OccGraph::transitive_occurrence`] with the short circuit removed, so
    /// that it reports the *worst* case rather than the lucky one.
    fn count_expansions(&self, src: Node, tgt: Node) -> usize {
        let (Some(s), Some(t)) = (self.lookup(src), self.lookup(tgt)) else {
            return 0;
        };
        let mut seen = vec![0u8; self.nodes.len()];
        let mut stack: Vec<(NodeIx, Occurrence)> = Vec::new();
        let mut expansions = 0usize;
        self.push_successors(s, Occurrence::oone(), t, &mut stack, &mut 0);
        while let Some((v, path)) = stack.pop() {
            let bit = 1u8 << (path as u8);
            if seen[v as usize] & bit != 0 {
                continue;
            }
            seen[v as usize] |= bit;
            expansions += 1;
            self.push_successors(v, path, t, &mut stack, &mut 0);
        }
        expansions
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax_internal::QNameId;

    fn q(n: u32) -> QNameId {
        QNameId(n)
    }

    fn d(n: u32) -> Node {
        Node::DefNode(q(n))
    }

    /// A tiny xorshift, so the growth measurements are reproducible and the
    /// crate does not grow a dependency on a random-number generator.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }

        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }

        fn occurrence(&mut self) -> Occurrence {
            Occurrence::ALL[(self.next() % 6) as usize]
        }
    }

    #[test]
    fn an_empty_graph_answers_unused() {
        let g = OccGraph::new();
        assert_eq!(g.transitive_occurrence(d(0), d(1)), Occurrence::Unused);
    }

    /// The reflexive query is about *cycles*, not about the empty walk.  If it
    /// returned `oone` — `StrictPos` — every datatype would be reported
    /// strictly positive.
    #[test]
    fn the_reflexive_query_is_about_cycles_not_the_empty_walk() {
        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(1), Occurrence::StrictPos);
        // No cycle through d(0): the answer must be `Unused`, not `StrictPos`.
        assert_eq!(g.transitive_occurrence(d(0), d(0)), Occurrence::Unused);

        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(0), Occurrence::GuardPos);
        assert_eq!(g.transitive_occurrence(d(0), d(0)), Occurrence::GuardPos);
    }

    /// A `JustNeg` self-loop is `Mixed`, not `JustNeg` — and that is the whole
    /// reason the query sums over *walks* rather than over simple paths.
    ///
    /// Going round the loop once is `JustNeg`; going round it twice is
    /// `otimes JustNeg JustNeg == JustPos` (the two-sign-flips case that
    /// upstream's haddock gets wrong and [`Occurrence`] documents).  The
    /// `oplus` of a negative and a positive is `Mixed`.  Reassuringly this is
    /// exactly `ostar JustNeg`, which is how the cubic oracle gets there.
    ///
    /// An implementation that stopped at simple paths would answer `JustNeg`
    /// here, and `JustNeg > Mixed` in the information order — it would report a
    /// strictly *less* alarming occurrence than the truth.  In this particular
    /// spot that happens not to change the accept/reject verdict, since the
    /// checker rejects anything `<= JustPos` and both are; but the general
    /// shape of that mistake is the shape of an unsoundness.
    #[test]
    fn a_negative_self_loop_is_mixed_because_walks_may_repeat() {
        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(0), Occurrence::JustNeg);
        assert_eq!(g.transitive_occurrence(d(0), d(0)), Occurrence::Mixed);

        use agda_utils::StarSemiRing;
        assert_eq!(Occurrence::JustNeg.ostar(), Occurrence::Mixed);
    }

    /// Two sign flips make a positive — the `otimes JustNeg JustNeg = JustPos`
    /// subtlety, observed through a two-step cycle.
    #[test]
    fn two_negative_steps_compose_to_just_pos() {
        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(1), Occurrence::JustNeg);
        g.add_raw_edge(d(1), d(0), Occurrence::JustNeg);
        assert_eq!(g.transitive_occurrence(d(0), d(0)), Occurrence::JustPos);
        assert_eq!(g.transitive_occurrence(d(0), d(1)), Occurrence::JustNeg);
    }

    /// A cycle that is negative *one way round* and positive the other is
    /// `Mixed`, and `Mixed` is what forbids the datatype.
    #[test]
    fn a_cycle_with_both_signs_is_mixed() {
        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(1), Occurrence::StrictPos);
        g.add_raw_edge(d(1), d(0), Occurrence::StrictPos);
        g.add_raw_edge(d(0), d(2), Occurrence::JustNeg);
        g.add_raw_edge(d(2), d(0), Occurrence::StrictPos);
        assert_eq!(g.transitive_occurrence(d(0), d(0)), Occurrence::Mixed);
    }

    /// `GuardPos` survives composition with `StrictPos` — that is what makes a
    /// recursive record "guarded" rather than "unguarded".
    #[test]
    fn guard_pos_survives_a_strictly_positive_cycle() {
        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(1), Occurrence::GuardPos);
        g.add_raw_edge(d(1), d(0), Occurrence::StrictPos);
        assert_eq!(g.transitive_occurrence(d(0), d(0)), Occurrence::GuardPos);
    }

    #[test]
    fn merging_edges_uses_the_semiring_meet() {
        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(1), Occurrence::StrictPos);
        g.add_raw_edge(d(0), d(1), Occurrence::JustNeg);
        assert_eq!(
            g.edge(d(0), d(1)).map(|e| e.occurrence),
            Some(Occurrence::Mixed)
        );
    }

    /* ---- the differential test against the Θ(V³) oracle ---- */

    fn random_graph(rng: &mut Rng, n: u32, edges: u32) -> OccGraph {
        let mut g = OccGraph::new();
        // Intern every node up front, so both algorithms agree on the node set
        // (and hence on the index order) even when a node has no edges at all.
        for i in 0..n {
            g.intern(d(i));
        }
        for _ in 0..edges {
            let s = rng.below(u64::from(n)) as u32;
            let t = rng.below(u64::from(n)) as u32;
            let o = rng.occurrence();
            g.add_raw_edge(d(s), d(t), o);
        }
        g
    }

    /// The load-bearing test.  On 200 random graphs, the linear-time DFS and
    /// the textbook cubic closure must agree on *every* source/target pair.
    ///
    /// This is the test that would catch a transcription error in
    /// `transitive_occurrence`, which is the one function in this file whose
    /// wrongness is a soundness bug rather than a crash.
    #[test]
    fn the_dfs_agrees_with_the_cubic_closure_on_random_graphs() {
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        for case in 0..200u32 {
            let n = 1 + rng.below(12) as u32;
            let e = rng.below(u64::from(n) * u64::from(n) + 1) as u32;
            let g = random_graph(&mut rng, n, e);
            let reference = g.all_pairs_closure_reference();
            for i in 0..n {
                for j in 0..n {
                    let dfs = g.transitive_occurrence(d(i), d(j));
                    let ii = g.node_index(d(i)).expect("interned");
                    let jj = g.node_index(d(j)).expect("interned");
                    assert_eq!(
                        dfs, reference[ii][jj],
                        "case {case}: graph {:?} disagrees at {i} -> {j}",
                        g.adjacency_list()
                    );
                }
            }
        }
    }

    /// `cyclic_components` is the mutual-reachability relation of
    /// `transitive_occurrence` (which `rules::decl::scc_of` relies on), on
    /// random graphs that include `Unused` edges.
    #[test]
    fn cyclic_components_agree_with_transitive_occurrence() {
        let mut rng = Rng(0x0123_4567_89AB_CDEF);
        for case in 0..300u32 {
            let n = 1 + rng.below(12) as u32;
            let e = rng.below(u64::from(n) * u64::from(n) + 1) as u32;
            let g = random_graph(&mut rng, n, e);
            let comps = g.cyclic_components();
            let reaches =
                |i: u32, j: u32| g.transitive_occurrence(d(i), d(j)) != Occurrence::Unused;
            for i in 0..n {
                let ci = comps[g.node_index(d(i)).expect("interned")];
                assert_eq!(ci.is_some(), reaches(i, i), "case {case}: cycle through {i}");
                for j in 0..n {
                    let cj = comps[g.node_index(d(j)).expect("interned")];
                    let same = ci.is_some() && ci == cj;
                    assert_eq!(
                        same,
                        i == j && reaches(i, i) || i != j && reaches(i, j) && reaches(j, i),
                        "case {case}: {i} ~ {j} in {:?}",
                        g.adjacency_list()
                    );
                }
            }
        }
    }

    /* ---- SCCs ---- */

    #[test]
    fn sccs_come_out_in_reverse_topological_order() {
        // 0 -> 1 -> 2 -> 1,  2 -> 3
        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(1), Occurrence::StrictPos);
        g.add_raw_edge(d(1), d(2), Occurrence::StrictPos);
        g.add_raw_edge(d(2), d(1), Occurrence::StrictPos);
        g.add_raw_edge(d(2), d(3), Occurrence::StrictPos);
        let sccs = g.sccs();
        // Every component must come before any component that points into it.
        let position = |n: Node| {
            sccs.iter()
                .position(|s| s.nodes().contains(&n))
                .expect("every node is in some component")
        };
        assert!(position(d(3)) < position(d(1)));
        assert!(position(d(1)) < position(d(0)));
        assert_eq!(position(d(1)), position(d(2)));
        assert!(matches!(sccs[position(d(1))], Scc::Cyclic(_)));
        assert!(matches!(sccs[position(d(0))], Scc::Acyclic(_)));
    }

    #[test]
    fn a_self_loop_is_a_cyclic_component() {
        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(0), Occurrence::StrictPos);
        assert_eq!(g.sccs(), vec![Scc::Cyclic(vec![d(0)])]);
    }

    /// A target that is never a source still has to be a node — upstream needs
    /// `addTargetNodesAsSource` for this; interning gives it for free.
    #[test]
    fn targets_that_are_never_sources_are_still_nodes() {
        let mut g = OccGraph::new();
        g.add_raw_edge(d(0), d(1), Occurrence::StrictPos);
        assert_eq!(g.node_count(), 2);
        assert_eq!(g.sccs().len(), 2);
    }

    /// Tarjan must not use the Rust stack: a path of 200 000 nodes would blow
    /// a recursive implementation long before this returns.
    #[test]
    fn sccs_are_iterative_far_past_the_rust_stack() {
        let n = 200_000u32;
        let mut g = OccGraph::new();
        for i in 0..n - 1 {
            g.add_raw_edge(d(i), d(i + 1), Occurrence::StrictPos);
        }
        assert_eq!(g.sccs().len(), n as usize);
    }

    /// Likewise the closure query.
    #[test]
    fn the_closure_is_iterative_far_past_the_rust_stack() {
        let n = 200_000u32;
        let mut g = OccGraph::new();
        for i in 0..n - 1 {
            g.add_raw_edge(d(i), d(i + 1), Occurrence::StrictPos);
        }
        // `GuardPos` rather than `JustNeg` on purpose: a negative edge would
        // reach `Mixed` and take the short circuit, so the search would not
        // have to explore the whole state space to answer.
        g.add_raw_edge(d(n - 1), d(0), Occurrence::GuardPos);
        assert_eq!(g.transitive_occurrence(d(0), d(0)), Occurrence::GuardPos);
    }

    /* ---- the growth curve ---- */

    /// The reason this file exists in this shape.
    ///
    /// Two algorithmic gaps in this project were invisible until they were
    /// measured at scale, so the closure gets a growth measurement rather than
    /// an argument.  A chain of `n` definitions, each occurring strictly
    /// positively in the next, with a negative edge closing the loop: the
    /// query `transitive_occurrence(v0, v0)` has to walk the whole chain.
    ///
    /// The measurement is the number of semiring products the query itself
    /// computes (`transitive_occurrence_counted`, of which
    /// `transitive_occurrence` is a wrapper), not time.  It used to be thread
    /// CPU time with a factor of eight of headroom, and it still flaked under
    /// parallel gate load (gate t137): a busy sibling hyperthread bills more
    /// CPU for the same work.  An operation count is exact, so the bounds can
    /// be tight: at most one product per edge per occurrence state (`6 * E`),
    /// and growth within 2x of the size ratio.  A Θ(V²) or Θ(V³) query — the
    /// reference closure put back as the production path, say — grows by
    /// 32²x or 32³x over this range and fails both.
    #[test]
    fn closure_growth_is_linear_not_cubic() {
        fn chain(n: u32) -> OccGraph {
            let mut g = OccGraph::new();
            for i in 0..n - 1 {
                g.add_raw_edge(d(i), d(i + 1), Occurrence::StrictPos);
            }
            g.add_raw_edge(d(n - 1), d(0), Occurrence::GuardPos);
            g
        }

        let sizes = [2_000u32, 8_000, 32_000, 64_000];
        let mut measurements = Vec::new();
        for &n in &sizes {
            let g = chain(n);
            let mut ops = 0u64;
            let answer = g.transitive_occurrence_counted(d(0), d(0), &mut ops);
            // Every chain closes with a `GuardPos` edge, so the cycle is
            // `StrictPos^(n-1) otimes GuardPos == GuardPos`.
            assert_eq!(answer, Occurrence::GuardPos, "at n = {n}");
            // `n` edges, six occurrence states per node.
            assert!(ops <= 6 * u64::from(n), "{ops} products for {n} edges");
            measurements.push((n, ops));
            // Captured unless the test is run with `--nocapture`.
            println!("n = {n:>7}  {ops:>9} products  {:>5.2} per edge", ops as f64 / f64::from(n));
        }

        let (n0, o0) = measurements[0];
        let (n1, o1) = *measurements.last().expect("non-empty");
        let size_ratio = f64::from(n1) / f64::from(n0);
        let op_ratio = o1 as f64 / o0.max(1) as f64;
        assert!(
            op_ratio < size_ratio * 2.0,
            "closure looks super-linear: {measurements:?} \
             (size x{size_ratio}, products x{op_ratio})"
        );
    }

    /// The same measurement in *operations* rather than wall clock, which is
    /// what actually pins the complexity down: a state is expanded at most
    /// once per `(node, occurrence)` pair, so the number of expansions is at
    /// most `6 * node_count` however dense the graph is.
    #[test]
    fn the_state_space_is_six_times_the_node_count() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for _ in 0..50 {
            let n = 1 + rng.below(40) as u32;
            let e = rng.below(u64::from(n) * u64::from(n) + 1) as u32;
            let g = random_graph(&mut rng, n, e);
            let expansions = g.count_expansions(d(0), d(0));
            assert!(
                expansions <= 6 * g.node_count(),
                "{expansions} expansions over {} nodes",
                g.node_count()
            );
        }
    }
}

