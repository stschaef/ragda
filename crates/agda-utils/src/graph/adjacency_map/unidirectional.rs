//! Mirrors `Agda.Utils.Graph.AdjacencyMap.Unidirectional`.
//!
//! Directed graphs (which can of course simulate undirected graphs),
//! represented as adjacency maps in the direction from source to target: each
//! source node maps to a map from target nodes to edge labels. At most one edge
//! is allowed between any two nodes; multigraphs are simulated by letting the
//! edge type be a collection (which is exactly what
//! `Agda.Termination.CallGraph` does, with a set of call matrices per edge).
//!
//! The stated complexities are worst case, with *n* the number of nodes and
//! *e* the number of edges.
//!
//! # Deviation from the Haskell original
//!
//! * **The adjacency map is private.** Upstream exports the `Graph` newtype's
//!   field, so any caller can build a graph that violates
//!   [`Graph::invariant`]. Here the field is private and
//!   [`Graph::from_adjacency_map`] restores the invariant on the way in (rule 4
//!   of `PORTING.md`: port the invariants, not just the types).
//!   [`Graph::into_adjacency_map`] gives the map back for callers that need to
//!   restructure a graph wholesale — `Agda.Termination.CallGraph`'s
//!   `combineNewOld` is the one in the tree.
//!
//! * **`BTreeMap`, not `HashMap`.** `Data.Map` is ordered, and several results
//!   here (the order of [`Graph::edges`], of [`Graph::sccs`], of the nodes
//!   within an SCC) are observable in the termination checker's verdict
//!   *reasons*. A hash map would make them depend on the hash seed.
//!
//! * **Iterators where upstream returns a list.** `nodes`, `edges` and `loops`
//!   come in two flavours: an allocation-free `*_iter` and upstream's
//!   collecting version. `sourceNodes`/`targetNodes`/`nodes`-as-a-`Set` are
//!   [`Graph::source_nodes`], [`Graph::target_nodes`] and [`Graph::node_set`].
//!
//! * **`mapWithEdge` and `filterEdges` take `(&source, &target, label)`**
//!   rather than an `Edge`, so that a non-`Copy` node type is not cloned once
//!   per edge just to be looked at.
//!
//! * **`insertWith` and friends mutate in place.** Upstream returns a new graph
//!   and relies on `Data.Map`'s sharing; a Rust `BTreeMap` has no such sharing,
//!   so `insert`/`insert_with`/`insert_edge`/`insert_edge_with` take
//!   `&mut self`. The pure `union`/`union_with`/`compose_with` take and return
//!   values.
//!
//! # Not ported
//!
//! These have no caller in the Rust tree yet and are not trivial enough to
//! port blind; they are listed so that a reader diffing the two trees can see
//! that nothing was silently dropped. Each is a faithful-port job in its own
//! right, not a gap to be papered over:
//!
//! * `filterNodesKeepingEdges` — needs `SemiRing e` and the acyclicity
//!   precondition, and the upstream implementation is explicitly marked as not
//!   carefully complexity-checked.
//! * `renameNodes`, `renameNodesMonotonic`, `WithUniqueInt`, `addUniqueInts` —
//!   used only by the size-constraint solver, which is not ported.
//! * `DAG`, `dagInvariant`, `oppositeDAG`, `reachable`, `sccDAG'`, `sccDAG`,
//!   `reachableFrom`, `reachableFromSet`, `walkSatisfying`, `longestPaths` —
//!   the reachability layer, used by `Agda.TypeChecking.SizedTypes.Solve`.
//! * `gaussJordanFloydWarshallMcNaughtonYamada(Reference)`,
//!   `transitiveClosure`, `transitiveReduction`, `complete`, `completeIter` —
//!   the closure layer. Note that the positivity checker no longer uses it
//!   (see `crates/agda-tc/src/positivity/graph.rs`), and that
//!   `Agda.Termination.CallGraph` has its own `complete`.
//! * The `Pretty` and `Show` instances — rendering is the renderer's job.

use std::collections::{BTreeMap, BTreeSet};

use crate::graph::scc;
use crate::null::Null;

/// An edge: `Agda.Utils.Graph.AdjacencyMap.Unidirectional.Edge`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Edge<N, E> {
    /// `source`: the outgoing node.
    pub source: N,
    /// `target`: the incoming node.
    pub target: N,
    /// `label`: the edge label (weight).
    pub label: E,
}

impl<N, E> Edge<N, E> {
    /// `transposeEdge`: reverse an edge. `O(1)`.
    pub fn transpose(self) -> Edge<N, E> {
        Edge { source: self.target, target: self.source, label: self.label }
    }
}

/// `Agda.Utils.Graph.AdjacencyMap.Unidirectional.Graph`: a directed graph with
/// nodes in `N` and edge labels in `E`.
///
/// The invariant [`Graph::invariant`] — every target node is also present as a
/// source node, possibly with no outgoing edges — is maintained by every
/// operation in this module. `Data.Graph.stronglyConnComp` requires it, and so
/// does [`Graph::sccs`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Graph<N, E> {
    graph: BTreeMap<N, BTreeMap<N, E>>,
}

// Written by hand rather than derived: `#[derive(Default)]` would demand
// `N: Default` and `E: Default`, which the empty graph plainly does not need.
impl<N, E> Default for Graph<N, E> {
    fn default() -> Self {
        Graph { graph: BTreeMap::new() }
    }
}

// ---------------------------------------------------------------------------
// Construction
// ---------------------------------------------------------------------------

impl<N, E> Graph<N, E> {
    /// `empty`: no nodes, no edges. `O(1)`.
    #[must_use]
    pub fn empty() -> Graph<N, E> {
        Graph::default()
    }

    /// The number of nodes. `O(1)`.
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.graph.len()
    }

    /// The number of edges. `O(n)`.
    ///
    /// Not upstream, which has no constant-ish-time edge count; the
    /// termination checker's completion measurements need one.
    #[must_use]
    pub fn edge_count(&self) -> usize {
        self.graph.values().map(BTreeMap::len).sum()
    }
}

impl<N: Ord, E> Graph<N, E> {
    /// `invariant`: every target node occurs as a key of the outer map.
    #[must_use]
    pub fn invariant(&self) -> bool {
        self.graph.values().all(|m| m.keys().all(|t| self.graph.contains_key(t)))
    }

    /// The underlying adjacency map. The inverse of
    /// [`Graph::from_adjacency_map`]; see this module's deviation note for why
    /// the field itself is private.
    #[must_use]
    pub fn into_adjacency_map(self) -> BTreeMap<N, BTreeMap<N, E>> {
        self.graph
    }

    /// A graph from an adjacency map, restoring [`Graph::invariant`] by adding
    /// any target that is missing as a key. `O(n + e log n)`.
    #[must_use]
    pub fn from_adjacency_map(graph: BTreeMap<N, BTreeMap<N, E>>) -> Graph<N, E>
    where
        N: Clone,
    {
        let mut g = Graph { graph };
        g.insert_missing_target_nodes();
        g
    }

    /// Add every target that is not already a key, with no outgoing edges.
    fn insert_missing_target_nodes(&mut self)
    where
        N: Clone,
    {
        let missing: Vec<N> = self
            .graph
            .values()
            .flat_map(BTreeMap::keys)
            .filter(|t| !self.graph.contains_key(*t))
            .cloned()
            .collect();
        for t in missing {
            self.graph.entry(t).or_default();
        }
    }
}

impl<N: Ord + Clone, E> Graph<N, E> {
    /// `fromNodes`: a completely disconnected graph with the given nodes.
    /// `O(n log n)`.
    pub fn from_nodes(ns: impl IntoIterator<Item = N>) -> Graph<N, E> {
        Graph { graph: ns.into_iter().map(|n| (n, BTreeMap::new())).collect() }
    }

    /// `singleton`: two nodes and a single connecting edge. `O(1)`.
    pub fn singleton(s: N, t: N, e: E) -> Graph<N, E> {
        let mut g = Graph::empty();
        g.insert(s, t, e);
        g
    }

    /// `insertWith f s t new`: insert an edge from `s` to `t`. If there is
    /// already an edge from `s` to `t` labelled `old`, the label becomes
    /// `f(new, old)` — note the argument order, which is upstream's and which
    /// matters for a non-commutative `f`. `O(log n)`.
    pub fn insert_with(&mut self, f: impl FnOnce(E, E) -> E, s: N, t: N, e: E) {
        // `insNode`: the target must exist as a key.
        self.graph.entry(t.clone()).or_default();
        let row = self.graph.entry(s).or_default();
        match row.remove(&t) {
            Some(old) => {
                row.insert(t, f(e, old));
            }
            None => {
                row.insert(t, e);
            }
        }
    }

    /// `insert`: insert an edge, overwriting any existing label. `O(log n)`.
    pub fn insert(&mut self, s: N, t: N, e: E) {
        self.insert_with(|new, _old| new, s, t, e);
    }

    /// `insertEdgeWith`.
    pub fn insert_edge_with(&mut self, f: impl FnOnce(E, E) -> E, edge: Edge<N, E>) {
        self.insert_with(f, edge.source, edge.target, edge.label);
    }

    /// `insertEdge`.
    pub fn insert_edge(&mut self, edge: Edge<N, E>) {
        self.insert(edge.source, edge.target, edge.label);
    }

    /// `fromEdgesWith f es`: later edges are combined with earlier ones using
    /// `f`. `O(|es| log n)`.
    pub fn from_edges_with(
        f: impl Fn(E, E) -> E + Copy,
        edges: impl IntoIterator<Item = Edge<N, E>>,
    ) -> Graph<N, E> {
        let mut g = Graph::empty();
        for edge in edges {
            g.insert_edge_with(f, edge);
        }
        g
    }

    /// `fromEdges es`: later edges overwrite earlier ones. `O(|es| log n)`.
    pub fn from_edges(edges: impl IntoIterator<Item = Edge<N, E>>) -> Graph<N, E> {
        Graph::from_edges_with(|new, _old| new, edges)
    }

    /// `unionWith f g g'`: the labels of `self` are the *first* argument to
    /// `f`.
    #[must_use]
    pub fn union_with(mut self, f: impl Fn(E, E) -> E, other: Graph<N, E>) -> Graph<N, E> {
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
        // Both operands satisfied the invariant, so every target of the result
        // is a key of one of them — but a key of `other` that `self` lacked is
        // now present, and `Map.unionWith` would have kept it too. This call
        // is therefore a no-op on well-formed input, and cheap insurance
        // otherwise.
        self.insert_missing_target_nodes();
        self
    }

    /// `union`: left-biased.
    #[must_use]
    pub fn union(self, other: Graph<N, E>) -> Graph<N, E> {
        self.union_with(|left, _right| left, other)
    }

    /// `unionsWith`.
    pub fn unions_with(
        f: impl Fn(E, E) -> E + Copy,
        gs: impl IntoIterator<Item = Graph<N, E>>,
    ) -> Graph<N, E> {
        gs.into_iter().fold(Graph::empty(), |acc, g| acc.union_with(f, g))
    }

    /// `unions`: left-biased.
    pub fn unions(gs: impl IntoIterator<Item = Graph<N, E>>) -> Graph<N, E> {
        Graph::unions_with(|left, _right| left, gs)
    }
}

// ---------------------------------------------------------------------------
// Queries
// ---------------------------------------------------------------------------

impl<N: Ord, E> Graph<N, E> {
    /// `lookup s t g`: the label of the edge from `s` to `t`, if any.
    /// `O(log n)`.
    ///
    /// Takes the nodes by value, as upstream does.
    pub fn lookup(&self, s: N, t: N) -> Option<&E> {
        self.graph.get(&s)?.get(&t)
    }

    /// All nodes, in ascending order. `O(n)`.
    pub fn nodes_iter(&self) -> impl Iterator<Item = &N> + '_ {
        self.graph.keys()
    }

    /// The graph's edges as `(source, target, label)`, ascending by
    /// `(source, target)`. `O(n + e)`.
    pub fn edges_iter(&self) -> impl Iterator<Item = (&N, &N, &E)> + '_ {
        self.graph.iter().flat_map(|(s, tes)| tes.iter().map(move |(t, e)| (s, t, e)))
    }

    /// `loops`: all self-loops. `O(n log n)`.
    pub fn loops_iter(&self) -> impl Iterator<Item = (&N, &E)> + '_ {
        self.graph.iter().filter_map(|(s, m)| m.get(s).map(|e| (s, e)))
    }

    /// `neighboursMap u g`: the nodes `v` with an edge `u -> v`, with their
    /// labels. `O(log n)`.
    pub fn neighbours_map(&self, s: N) -> Option<&BTreeMap<N, E>> {
        self.graph.get(&s)
    }

    /// `neighbours u g`. `O(log n + |neighbours u g|)`.
    pub fn neighbours(&self, s: N) -> impl Iterator<Item = (&N, &E)> + '_ {
        self.graph.get(&s).into_iter().flat_map(BTreeMap::iter)
    }

    /// `discrete`: no edges other than `null` ones. `O(n + e)`.
    #[must_use]
    pub fn discrete(&self) -> bool
    where
        E: Null,
    {
        self.graph.values().all(|m| m.values().all(Null::is_null))
    }
}

impl<N: Ord + Clone, E> Graph<N, E> {
    /// `nodes`: all nodes, with or without edges. `O(n)`.
    #[must_use]
    pub fn node_set(&self) -> BTreeSet<N> {
        self.graph.keys().cloned().collect()
    }

    /// `sourceNodes`: nodes with outgoing edges. `O(n)`.
    #[must_use]
    pub fn source_nodes(&self) -> BTreeSet<N> {
        self.graph.iter().filter(|(_, m)| !m.is_empty()).map(|(s, _)| s.clone()).collect()
    }

    /// `targetNodes`: nodes with incoming edges. `O(n + e log n)`.
    #[must_use]
    pub fn target_nodes(&self) -> BTreeSet<N> {
        self.graph.values().flat_map(BTreeMap::keys).cloned().collect()
    }

    /// `isolatedNodes`: nodes with neither incoming nor outgoing edges.
    /// `O(n + e log n)`.
    #[must_use]
    pub fn isolated_nodes(&self) -> BTreeSet<N> {
        let nodes = self.node_set();
        let src = self.source_nodes();
        let tgt = self.target_nodes();
        nodes.into_iter().filter(|n| !src.contains(n) && !tgt.contains(n)).collect()
    }

    /// `computeNodes`. `O(n + e log n)`.
    #[must_use]
    pub fn compute_nodes(&self) -> Nodes<N> {
        Nodes {
            src_nodes: self.source_nodes(),
            tgt_nodes: self.target_nodes(),
            all_nodes: self.node_set(),
        }
    }

    /// `edgesFrom g ns`: all edges originating in the given nodes.
    /// `O(|ns| log n + |result|)`.
    pub fn edges_from(&self, ss: impl IntoIterator<Item = N>) -> Vec<Edge<N, E>>
    where
        E: Clone,
    {
        let mut out = Vec::new();
        for s in ss {
            if let Some(m) = self.graph.get(&s) {
                for (t, e) in m {
                    out.push(Edge { source: s.clone(), target: t.clone(), label: e.clone() });
                }
            }
        }
        out
    }

    /// `edgesTo g ns`: all edges ending in the given nodes. `O(|ns| n log n)`.
    pub fn edges_to(&self, ts: &[N]) -> Vec<Edge<N, E>>
    where
        E: Clone,
    {
        let mut out = Vec::new();
        for (s, m) in &self.graph {
            for t in ts {
                if let Some(e) = m.get(t) {
                    out.push(Edge { source: s.clone(), target: t.clone(), label: e.clone() });
                }
            }
        }
        out
    }

    /// `edges`. `O(n + e)`.
    #[must_use]
    pub fn edges(&self) -> Vec<Edge<N, E>>
    where
        E: Clone,
    {
        self.edges_iter()
            .map(|(s, t, e)| Edge { source: s.clone(), target: t.clone(), label: e.clone() })
            .collect()
    }

    /// `loops`: all self-loops. `O(n log n)`.
    #[must_use]
    pub fn loops(&self) -> Vec<(N, E)>
    where
        E: Clone,
    {
        self.loops_iter().map(|(s, e)| (s.clone(), e.clone())).collect()
    }

    /// `diagonal`: all self-loops, as edges. `O(n log n)`.
    #[must_use]
    pub fn diagonal(&self) -> Vec<Edge<N, E>>
    where
        E: Clone,
    {
        self.loops_iter()
            .map(|(s, e)| Edge { source: s.clone(), target: s.clone(), label: e.clone() })
            .collect()
    }
}

/// `Agda.Utils.Graph.AdjacencyMap.Unidirectional.Nodes`: the various kinds of
/// node of a graph.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Nodes<N> {
    /// `srcNodes`: nodes with outgoing edges.
    pub src_nodes: BTreeSet<N>,
    /// `tgtNodes`: nodes with incoming edges.
    pub tgt_nodes: BTreeSet<N>,
    /// `allNodes`: all nodes, with or without edges.
    pub all_nodes: BTreeSet<N>,
}

// ---------------------------------------------------------------------------
// Transformation
// ---------------------------------------------------------------------------

impl<N: Ord + Clone, E> Graph<N, E> {
    /// `fmap`: relabel every edge. `O(n + e)`.
    #[must_use]
    pub fn map<E2>(self, f: impl Fn(E) -> E2) -> Graph<N, E2> {
        self.map_with_edge(|_s, _t, e| f(e))
    }

    /// `mapWithEdge`: relabel every edge, with the endpoints available.
    /// `O(n + e)`.
    ///
    /// Takes `(&source, &target, label)` rather than an `Edge`; see this
    /// module's deviation note.
    #[must_use]
    pub fn map_with_edge<E2>(self, f: impl Fn(&N, &N, E) -> E2) -> Graph<N, E2> {
        let graph = self
            .graph
            .into_iter()
            .map(|(s, row)| {
                let row = row.into_iter().map(|(t, e)| {
                    let e2 = f(&s, &t, e);
                    (t, e2)
                });
                let row: BTreeMap<N, E2> = row.collect();
                (s, row)
            })
            .collect();
        Graph { graph }
    }

    /// `mapLoops`: transform only the self-loops. `O(n log n)`.
    #[must_use]
    pub fn map_loops(mut self, f: impl Fn(E) -> E) -> Graph<N, E> {
        let sources: Vec<N> = self.graph.keys().cloned().collect();
        for s in sources {
            let row = self.graph.get_mut(&s).expect("key taken from the map itself");
            if let Some(e) = row.remove(&s) {
                row.insert(s, f(e));
            }
        }
        self
    }

    /// `transpose`: the opposite graph, with all edges reversed.
    /// `O((n + e) log n)`.
    #[must_use]
    pub fn transpose(self) -> Graph<N, E> {
        let isolated = self.isolated_nodes();
        let mut out: Graph<N, E> = Graph::from_nodes(isolated);
        for (s, row) in self.graph {
            for (t, e) in row {
                // `fromEdges` is later-edge-wins, and `union` is left-biased
                // with the transposed edges on the left.
                out.insert(t, s.clone(), e);
            }
        }
        out
    }

    /// `clean`: remove `null` edges. `O(n + e)`.
    #[must_use]
    pub fn clean(mut self) -> Graph<N, E>
    where
        E: Null,
    {
        for row in self.graph.values_mut() {
            row.retain(|_, e| !e.is_null());
        }
        self
    }

    /// `filterNodes p`: keep exactly the nodes satisfying `p`, dropping every
    /// edge to or from a removed node. `O(n + e)`.
    #[must_use]
    pub fn filter_nodes(mut self, p: impl Fn(&N) -> bool) -> Graph<N, E> {
        self.graph.retain(|s, _| p(s));
        for row in self.graph.values_mut() {
            row.retain(|t, _| p(t));
        }
        self
    }

    /// `removeNodes ns`. `O((n + e) log |ns|)`.
    #[must_use]
    pub fn remove_nodes(self, ns: &BTreeSet<N>) -> Graph<N, E> {
        self.filter_nodes(|n| !ns.contains(n))
    }

    /// `removeNode n`. `O(n + e)`.
    #[must_use]
    pub fn remove_node(self, n: &N) -> Graph<N, E> {
        self.filter_nodes(|m| m != n)
    }

    /// `removeEdge s t`: remove the edge from `s` to `t`, if any. `O(log n)`.
    ///
    /// Note that this keeps both endpoints as nodes, as upstream's
    /// `Map.adjust (Map.delete t) s` does.
    #[must_use]
    pub fn remove_edge(mut self, s: &N, t: &N) -> Graph<N, E> {
        if let Some(row) = self.graph.get_mut(s) {
            row.remove(t);
        }
        self
    }

    /// `filterEdges`: keep only the edges satisfying the predicate.
    /// `O(n + e)`.
    #[must_use]
    pub fn filter_edges(mut self, p: impl Fn(&N, &N, &E) -> bool) -> Graph<N, E> {
        for (s, row) in &mut self.graph {
            row.retain(|t, e| p(s, t, e));
        }
        self
    }

    /// `unzip`. `O(n + e)`.
    #[must_use]
    pub fn unzip<E1, E2>(self) -> (Graph<N, E1>, Graph<N, E2>)
    where
        E: Into<(E1, E2)>,
    {
        let mut left: BTreeMap<N, BTreeMap<N, E1>> = BTreeMap::new();
        let mut right: BTreeMap<N, BTreeMap<N, E2>> = BTreeMap::new();
        for (s, row) in self.graph {
            let mut l = BTreeMap::new();
            let mut r = BTreeMap::new();
            for (t, e) in row {
                let (a, b) = e.into();
                l.insert(t.clone(), a);
                r.insert(t, b);
            }
            left.insert(s.clone(), l);
            right.insert(s, r);
        }
        (Graph { graph: left }, Graph { graph: right })
    }
}

impl<N: Ord + Clone, E> Graph<N, E> {
    /// `composeWith times plus g g'`: all paths `s --c--> t --d--> u` with the
    /// first edge in `g` and the second in `g'`, giving
    /// `edge(s, u) = Σ_i (c_i times d_i)`.
    ///
    /// For every edge `s -> t` of `g` we look up all edges out of `t` in `g'`,
    /// so this costs `Σ_{s→t ∈ g} outdeg_{g'}(t)` calls to `times`.
    ///
    /// Precondition (upstream's): the two graphs have the same nodes.
    pub fn compose_with<C, D>(
        times: impl Fn(&C, &D) -> E,
        plus: impl Fn(E, E) -> E,
        g: &Graph<N, C>,
        g2: &Graph<N, D>,
    ) -> Graph<N, E> {
        let mut out: BTreeMap<N, BTreeMap<N, E>> = BTreeMap::new();
        for (s, row) in &g.graph {
            let dest = out.entry(s.clone()).or_default();
            for (t, c) in row {
                let Some(row2) = g2.graph.get(t) else { continue };
                for (u, d) in row2 {
                    let e = times(c, d);
                    match dest.remove(u) {
                        // `Map.fromListWith plus` applies `plus new old`.
                        Some(old) => {
                            dest.insert(u.clone(), plus(e, old));
                        }
                        None => {
                            dest.insert(u.clone(), e);
                        }
                    }
                }
            }
        }
        // Upstream's `Map.map comp g` keeps exactly `g`'s keys; the
        // precondition makes that enough, and this restores the invariant when
        // it does not hold.
        Graph::from_adjacency_map(out)
    }
}

// ---------------------------------------------------------------------------
// Strongly connected components
// ---------------------------------------------------------------------------

impl<N: Ord + Clone, E> Graph<N, E> {
    /// `sccs`: the strongly connected components, in reverse topological
    /// order.
    ///
    /// Upstream is `map flattenSCC . sccs'`, where `sccs'` hands the adjacency
    /// lists to `Data.Graph.stronglyConnComp`. Here the search is
    /// [`crate::graph::scc::sccs`], and the nodes *within* a component are
    /// sorted: the partition is canonical but the DFS unwind order is not
    /// something upstream promises either, and the termination checker's
    /// output would otherwise depend on it.
    ///
    /// The components themselves come out in the order the search finishes
    /// them, which is a reverse topological order — the same *kind* of order
    /// `Data.Graph.stronglyConnComp` produces, though not necessarily the same
    /// permutation of mutually incomparable components.
    #[must_use]
    pub fn sccs(&self) -> Vec<Vec<N>> {
        let nodes: Vec<&N> = self.graph.keys().collect();
        let index: BTreeMap<&N, u32> =
            nodes.iter().enumerate().map(|(i, n)| (*n, i as u32)).collect();
        let adjacency: Vec<Vec<u32>> = self
            .graph
            .values()
            .map(|row| {
                row.keys()
                    .map(|t| *index.get(t).expect("invariant: every target node is a key"))
                    .collect()
            })
            .collect();
        scc::sccs(&adjacency)
            .into_iter()
            .map(|component| {
                let mut c: Vec<N> =
                    component.into_iter().map(|i| nodes[i as usize].clone()).collect();
                c.sort();
                c
            })
            .collect()
    }

    /// The strongly connected components that are *cyclic*: a component of two
    /// or more nodes, or a single node with a self-loop.
    ///
    /// Not upstream as such — upstream reads the distinction off
    /// `Data.Graph.SCC`'s `AcyclicSCC`/`CyclicSCC` constructors, which
    /// [`Graph::sccs`] does not reproduce. `Agda.Termination.RecCheck.recursive`
    /// is the caller that needs it.
    #[must_use]
    pub fn cyclic_sccs(&self) -> Vec<Vec<N>> {
        self.sccs()
            .into_iter()
            .filter(|c| {
                c.len() > 1
                    || c.first().is_some_and(|n| {
                        self.graph.get(n).is_some_and(|row| row.contains_key(n))
                    })
            })
            .collect()
    }

    /// `acyclic`: true iff no strongly connected component is cyclic.
    #[must_use]
    pub fn acyclic(&self) -> bool {
        self.cyclic_sccs().is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn g_from(edges: &[(i32, i32, i32)]) -> Graph<i32, i32> {
        Graph::from_edges(
            edges.iter().map(|&(s, t, l)| Edge { source: s, target: t, label: l }),
        )
    }

    #[test]
    fn the_target_is_a_key_invariant_holds_after_insertion() {
        let mut g: Graph<i32, i32> = Graph::empty();
        g.insert(1, 2, 10);
        g.insert(2, 3, 20);
        assert!(g.invariant());
        assert_eq!(g.nodes_iter().copied().collect::<Vec<_>>(), vec![1, 2, 3]);
        assert_eq!(g.edge_count(), 2);
        assert_eq!(g.node_count(), 3);
    }

    #[test]
    fn insert_with_applies_the_combiner_to_new_then_old() {
        let mut g: Graph<i32, String> = Graph::empty();
        g.insert(1, 2, "old".to_string());
        g.insert_with(|new, old| format!("{new}+{old}"), 1, 2, "new".to_string());
        assert_eq!(g.lookup(1, 2).map(String::as_str), Some("new+old"));
    }

    #[test]
    fn insert_overwrites_and_from_edges_keeps_the_last_edge() {
        let g = g_from(&[(1, 2, 3), (1, 2, 4)]);
        assert_eq!(g.lookup(1, 2), Some(&4));
    }

    #[test]
    fn from_edges_with_combines_new_and_old() {
        let g: Graph<i32, i32> = Graph::from_edges_with(
            |new, old| new + old,
            [
                Edge { source: 1, target: 2, label: 3 },
                Edge { source: 1, target: 2, label: 4 },
            ],
        );
        assert_eq!(g.lookup(1, 2), Some(&7));
    }

    #[test]
    fn union_with_puts_the_left_label_first() {
        let a = g_from(&[(1, 2, 1)]);
        let b = g_from(&[(1, 2, 2), (3, 4, 5)]);
        let u = a.union_with(|left, right| left * 10 + right, b);
        assert_eq!(u.lookup(1, 2), Some(&12));
        assert_eq!(u.lookup(3, 4), Some(&5));
        assert!(u.invariant());
    }

    #[test]
    fn union_is_left_biased() {
        let a = g_from(&[(1, 2, 1)]);
        let b = g_from(&[(1, 2, 2)]);
        assert_eq!(a.union(b).lookup(1, 2), Some(&1));
    }

    #[test]
    fn unions_is_a_fold_of_union() {
        let gs = vec![g_from(&[(1, 2, 1)]), g_from(&[(1, 2, 2)]), g_from(&[(2, 3, 3)])];
        let u = Graph::unions(gs);
        assert_eq!(u.lookup(1, 2), Some(&1));
        assert_eq!(u.lookup(2, 3), Some(&3));
    }

    #[test]
    fn node_classification() {
        // 1 -> 2, and an isolated 3.
        let mut g = g_from(&[(1, 2, 0)]);
        g = g.union(Graph::from_nodes([3]));
        let ns = g.compute_nodes();
        assert_eq!(ns.all_nodes, [1, 2, 3].into_iter().collect());
        assert_eq!(ns.src_nodes, [1].into_iter().collect());
        assert_eq!(ns.tgt_nodes, [2].into_iter().collect());
        assert_eq!(g.isolated_nodes(), [3].into_iter().collect());
    }

    #[test]
    fn neighbours_and_edges_from_and_to() {
        let g = g_from(&[(1, 2, 12), (1, 3, 13), (2, 3, 23)]);
        assert_eq!(g.neighbours(1).map(|(t, e)| (*t, *e)).collect::<Vec<_>>(), vec![
            (2, 12),
            (3, 13)
        ]);
        assert_eq!(g.edges_from([1]).len(), 2);
        assert_eq!(g.edges_to(&[3]).len(), 2);
        assert!(g.neighbours_map(3).is_some_and(BTreeMap::is_empty));
    }

    #[test]
    fn loops_and_diagonal_see_only_self_edges() {
        let g = g_from(&[(1, 1, 11), (1, 2, 12), (2, 2, 22)]);
        assert_eq!(g.loops(), vec![(1, 11), (2, 22)]);
        assert_eq!(g.diagonal().len(), 2);
        assert!(g.diagonal().iter().all(|e| e.source == e.target));
    }

    #[test]
    fn edges_are_ascending_in_source_then_target() {
        let g = g_from(&[(2, 1, 0), (1, 3, 0), (1, 2, 0)]);
        let es: Vec<(i32, i32)> = g.edges().into_iter().map(|e| (e.source, e.target)).collect();
        assert_eq!(es, vec![(1, 2), (1, 3), (2, 1)]);
    }

    #[test]
    fn transpose_reverses_every_edge_and_keeps_isolated_nodes() {
        let mut g = g_from(&[(1, 2, 7)]);
        g = g.union(Graph::from_nodes([9]));
        let t = g.transpose();
        assert_eq!(t.lookup(2, 1), Some(&7));
        assert_eq!(t.lookup(1, 2), None);
        assert!(t.node_set().contains(&9));
        assert!(t.invariant());
    }

    #[test]
    fn transposing_twice_is_the_identity() {
        let g = g_from(&[(1, 2, 7), (2, 3, 8), (3, 1, 9), (1, 1, 1)]);
        assert_eq!(g.clone().transpose().transpose(), g);
    }

    #[test]
    fn map_with_edge_sees_the_endpoints() {
        let g = g_from(&[(1, 2, 5)]);
        let g = g.map_with_edge(|s, t, e| (*s, *t, e));
        assert_eq!(g.lookup(1, 2), Some(&(1, 2, 5)));
    }

    #[test]
    fn map_loops_only_touches_self_edges() {
        let g = g_from(&[(1, 1, 1), (1, 2, 1)]);
        let g = g.map_loops(|e| e + 100);
        assert_eq!(g.lookup(1, 1), Some(&101));
        assert_eq!(g.lookup(1, 2), Some(&1));
    }

    #[test]
    fn clean_removes_null_labels_and_discrete_detects_them() {
        let g: Graph<i32, ()> = Graph::from_edges([Edge { source: 1, target: 2, label: () }]);
        assert!(g.discrete());
        let g = g.clean();
        assert_eq!(g.edge_count(), 0);
        // The nodes stay.
        assert_eq!(g.node_count(), 2);
    }

    #[test]
    fn filter_nodes_drops_edges_at_both_ends() {
        let g = g_from(&[(1, 2, 0), (2, 3, 0), (3, 1, 0)]);
        let g = g.filter_nodes(|n| *n != 2);
        assert_eq!(g.node_count(), 2);
        assert_eq!(g.edge_count(), 1);
        assert_eq!(g.lookup(3, 1), Some(&0));
        assert!(g.invariant());
    }

    #[test]
    fn remove_node_and_remove_edge() {
        let g = g_from(&[(1, 2, 0), (2, 3, 0)]);
        assert_eq!(g.clone().remove_node(&2).edge_count(), 0);
        let g = g.remove_edge(&1, &2);
        assert_eq!(g.edge_count(), 1);
        // `removeEdge` keeps the nodes.
        assert_eq!(g.node_count(), 3);
    }

    #[test]
    fn filter_edges_keeps_the_nodes() {
        let g = g_from(&[(1, 2, 1), (2, 3, 2)]);
        let g = g.filter_edges(|_, _, e| *e > 1);
        assert_eq!(g.edge_count(), 1);
        assert_eq!(g.node_count(), 3);
    }

    #[test]
    fn unzip_splits_the_labels() {
        let g: Graph<i32, (i32, bool)> =
            Graph::from_edges([Edge { source: 1, target: 2, label: (7, true) }]);
        let (a, b) = g.unzip::<i32, bool>();
        assert_eq!(a.lookup(1, 2), Some(&7));
        assert_eq!(b.lookup(1, 2), Some(&true));
    }

    #[test]
    fn compose_with_finds_two_step_paths() {
        let g = g_from(&[(1, 2, 3)]);
        let g2 = g_from(&[(2, 4, 5)]);
        let c = Graph::compose_with(|a: &i32, b: &i32| a * b, |a, b| a + b, &g, &g2);
        assert_eq!(c.lookup(1, 4), Some(&15));
        assert_eq!(c.edge_count(), 1);
        assert!(c.invariant());
    }

    #[test]
    fn compose_with_sums_parallel_paths() {
        // 1 -> 2 -> 4 and 1 -> 3 -> 4.
        let g = g_from(&[(1, 2, 2), (1, 3, 3)]);
        let g2 = g_from(&[(2, 4, 10), (3, 4, 100)]);
        let c = Graph::compose_with(|a: &i32, b: &i32| a * b, |a, b| a + b, &g, &g2);
        assert_eq!(c.lookup(1, 4), Some(&320));
    }

    #[test]
    fn sccs_finds_cycles_and_singletons() {
        let g = g_from(&[(1, 2, 0), (2, 3, 0), (3, 1, 0), (3, 4, 0)]);
        let mut sccs = g.sccs();
        sccs.sort();
        assert_eq!(sccs, vec![vec![1, 2, 3], vec![4]]);
        assert_eq!(g.cyclic_sccs(), vec![vec![1, 2, 3]]);
        assert!(!g.acyclic());
    }

    #[test]
    fn a_self_loop_is_cyclic_but_a_lone_node_is_not() {
        let g = g_from(&[(1, 1, 0)]);
        assert_eq!(g.cyclic_sccs(), vec![vec![1]]);
        let g = g_from(&[(1, 2, 0)]);
        assert!(g.cyclic_sccs().is_empty());
        assert!(g.acyclic());
    }

    #[test]
    fn sccs_come_out_in_reverse_topological_order() {
        let g = g_from(&[(1, 2, 0), (2, 3, 0)]);
        assert_eq!(g.sccs(), vec![vec![3], vec![2], vec![1]]);
    }

    #[test]
    fn from_adjacency_map_restores_the_invariant() {
        let mut m: BTreeMap<i32, BTreeMap<i32, i32>> = BTreeMap::new();
        m.entry(1).or_default().insert(2, 0);
        let g = Graph::from_adjacency_map(m);
        assert!(g.invariant());
        assert_eq!(g.node_count(), 2);
    }
}
