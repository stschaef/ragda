//! Mirrors `Agda.Utils.Graph.*`.
//!
//! Upstream has two graph modules under `Agda.Utils.Graph`:
//! `AdjacencyMap.Unidirectional` (ported, in
//! [`adjacency_map::unidirectional`]) and `TopSort` (not ported — its only
//! caller is the record-field reordering in the scope checker, which will
//! bring it with it).
//!
//! [`scc`] has no upstream counterpart: it is the Rust stand-in for
//! `Data.Graph.stronglyConnComp`, which upstream shares between the
//! adjacency-map graph and the positivity checker's occurrence graph.

pub mod adjacency_map;
pub mod scc;
