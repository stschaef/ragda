//! Strongly connected components of a densely indexed directed graph.
//!
//! There is no `Agda.Utils.*` module corresponding to this file: upstream gets
//! its strongly connected components from `Data.Graph.stronglyConnComp` in
//! `containers`, and calls it from (at least) two places that are otherwise
//! unrelated —
//!
//! * `Agda.Utils.Graph.AdjacencyMap.Unidirectional.sccs'`, over the immutable
//!   adjacency-map graph in [`super::adjacency_map::unidirectional`], and
//! * `Agda.TypeChecking.Positivity.OccurrenceAnalysis.stronglyConnComp`, over
//!   the mutable hash-table occurrence graph.
//!
//! This module is the Rust stand-in for that shared library function, so that
//! the two callers share one implementation exactly as they do upstream. It is
//! deliberately *only* the algorithm: the graph representations on either side
//! are genuinely different and are not unified.
//!
//! # Deviation from the Haskell original
//!
//! * **Tarjan, not Kosaraju.** `Data.Graph.stronglyConnComp` builds a spanning
//!   forest with `Data.Tree` and reverses the graph; this is Tarjan's
//!   algorithm. Both produce the components in *a* reverse topological order,
//!   and both produce the same partition, but the permutation of mutually
//!   incomparable components need not agree. Callers that care about a
//!   canonical order must impose one themselves (the adjacency-map wrapper
//!   sorts within each component for exactly this reason).
//!
//! * **Iterative.** The recursion depth of the textbook formulation is the
//!   length of the longest simple path, which on a real mutual block or
//!   occurrence graph is tens of thousands of nodes. The depth-first search
//!   below keeps its call stack in a `Vec`.
//!
//! * **Dense indices.** Nodes are `0 .. adjacency.len()`. Both callers already
//!   have, or can cheaply build, such an indexing; keeping the shared core free
//!   of a node type avoids a hash/tree lookup in the innermost loop.

/// The strongly connected components of the graph whose node `v` has the
/// successors `adjacency[v]`, in reverse topological order: a component is
/// emitted only after every component reachable from it.
///
/// Within a component the nodes appear in the order Tarjan's stack unwinds
/// them, which puts the component's DFS entry point (its "root") **last**.
/// Callers that want a canonical order should sort.
///
/// The successor lists are visited in the order given, and the roots in index
/// order, so the output is a deterministic function of the input.
///
/// # Panics
///
/// Panics if any successor index is out of range.
#[must_use]
pub fn sccs(adjacency: &[Vec<u32>]) -> Vec<Vec<u32>> {
    let n = adjacency.len();
    // `index[v] == UNVISITED` means "not yet discovered".
    const UNVISITED: u32 = u32::MAX;
    let mut index = vec![UNVISITED; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut stack: Vec<u32> = Vec::new();
    let mut next_index: u32 = 0;
    let mut out: Vec<Vec<u32>> = Vec::new();

    // An explicit call stack: `(node, index of the next successor to visit)`.
    let mut frames: Vec<(u32, usize)> = Vec::new();

    for root in 0..n {
        if index[root] != UNVISITED {
            continue;
        }
        frames.push((root as u32, 0));
        index[root] = next_index;
        lowlink[root] = next_index;
        next_index += 1;
        stack.push(root as u32);
        on_stack[root] = true;

        while let Some(&mut (v, ref mut cursor)) = frames.last_mut() {
            let vs = v as usize;
            if *cursor < adjacency[vs].len() {
                let w = adjacency[vs][*cursor];
                *cursor += 1;
                let ws = w as usize;
                if index[ws] == UNVISITED {
                    index[ws] = next_index;
                    lowlink[ws] = next_index;
                    next_index += 1;
                    stack.push(w);
                    on_stack[ws] = true;
                    frames.push((w, 0));
                } else if on_stack[ws] {
                    lowlink[vs] = lowlink[vs].min(index[ws]);
                }
            } else {
                frames.pop();
                if lowlink[vs] == index[vs] {
                    let mut component: Vec<u32> = Vec::new();
                    loop {
                        let w = stack.pop().expect("Tarjan stack underflow");
                        on_stack[w as usize] = false;
                        component.push(w);
                        if w == v {
                            break;
                        }
                    }
                    out.push(component);
                }
                if let Some(&mut (parent, _)) = frames.last_mut() {
                    let ps = parent as usize;
                    lowlink[ps] = lowlink[ps].min(lowlink[vs]);
                }
            }
        }
    }

    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// Canonical form: each component sorted, and the list of components
    /// sorted, so that a test can talk about the partition without pinning the
    /// (valid but arbitrary) order of incomparable components.
    fn canonical(mut cs: Vec<Vec<u32>>) -> Vec<Vec<u32>> {
        for c in &mut cs {
            c.sort_unstable();
        }
        cs.sort();
        cs
    }

    #[test]
    fn the_empty_graph_has_no_components() {
        assert!(sccs(&[]).is_empty());
    }

    #[test]
    fn isolated_nodes_are_their_own_components() {
        assert_eq!(canonical(sccs(&[vec![], vec![], vec![]])), vec![vec![0], vec![1], vec![2]]);
    }

    #[test]
    fn a_cycle_is_one_component() {
        // 0 -> 1 -> 2 -> 0, plus 2 -> 3.
        let adj = vec![vec![1], vec![2], vec![0, 3], vec![]];
        assert_eq!(canonical(sccs(&adj)), vec![vec![0, 1, 2], vec![3]]);
    }

    #[test]
    fn a_self_loop_is_a_singleton_component() {
        let adj = vec![vec![0]];
        assert_eq!(sccs(&adj), vec![vec![0]]);
    }

    #[test]
    fn components_come_out_in_reverse_topological_order() {
        // 0 -> 1 -> 2, a chain: 2 must be emitted before 1 before 0.
        let adj = vec![vec![1], vec![2], vec![]];
        assert_eq!(sccs(&adj), vec![vec![2], vec![1], vec![0]]);
    }

    #[test]
    fn every_node_occurs_in_exactly_one_component() {
        // A slightly tangled graph.
        let adj = vec![
            vec![1, 3],
            vec![2],
            vec![0],
            vec![4],
            vec![5],
            vec![3, 6],
            vec![],
        ];
        let cs = sccs(&adj);
        let all: Vec<u32> = cs.iter().flatten().copied().collect();
        let distinct: BTreeSet<u32> = all.iter().copied().collect();
        assert_eq!(all.len(), 7);
        assert_eq!(distinct.len(), 7);
        assert_eq!(canonical(cs), vec![vec![0, 1, 2], vec![3, 4, 5], vec![6]]);
    }

    #[test]
    fn the_root_of_a_component_comes_last() {
        // 0 -> 1 -> 0: the DFS enters at 0, so 0 unwinds last.
        let adj = vec![vec![1], vec![0]];
        assert_eq!(sccs(&adj), vec![vec![1, 0]]);
    }

    #[test]
    fn a_long_chain_does_not_overflow_the_stack() {
        // A recursive Tarjan would recurse 200_000 deep here.
        let n = 200_000usize;
        let adj: Vec<Vec<u32>> =
            (0..n).map(|i| if i + 1 < n { vec![(i + 1) as u32] } else { vec![] }).collect();
        assert_eq!(sccs(&adj).len(), n);
    }

    #[test]
    fn a_long_cycle_is_a_single_component() {
        let n = 200_000usize;
        let adj: Vec<Vec<u32>> = (0..n).map(|i| vec![((i + 1) % n) as u32]).collect();
        let cs = sccs(&adj);
        assert_eq!(cs.len(), 1);
        assert_eq!(cs[0].len(), n);
    }
}
