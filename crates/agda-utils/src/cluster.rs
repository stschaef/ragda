//! Mirrors `Agda.Utils.Cluster`.
//!
//! Given a function assigning each element a list of "characteristics",
//! partition a list of elements into groups such that every element in a
//! group shares at least one characteristic with at least one other element
//! of that group -- implemented, as upstream is, via union-find over the
//! characteristics.
//!
//! # Deviation from the Haskell original
//! - Upstream's union-find comes from `Data.Equivalence.Monad`, an
//!   imperative `STRef`-backed union-find run inside `runEquivM`. No
//!   union-find crate is a workspace dependency (see `PORTING.md`/the
//!   workspace `Cargo.toml`), so this module carries its own small
//!   path-compressed, union-by-rank union-find; it is a private
//!   implementation detail, since nothing outside this module needs a
//!   generic union-find.
//! - Upstream exposes four entry points that differ only in whether the
//!   input is `[a]` or already `NonEmpty a`, and whether the caller supplies
//!   `a -> NonEmpty c` or has already paired every `a` with its
//!   characteristics (`cluster`, `cluster'`, `cluster1`, `cluster1'`). They
//!   collapse here into the single [`cluster`], which takes the
//!   characteristics function directly; a caller that already has `(a,
//!   characteristics)` pairs can pass a closure indexing into its own map or
//!   table. Following the task brief, this uses plain `Vec` rather than
//!   `List1`/`NonEmpty` for "the non-empty lists" throughout.
//! - Upstream requires the characteristics list to be non-empty (`NonEmpty
//!   c`); here an element with zero characteristics simply forms its own
//!   singleton cluster (it shares nothing with anything else, by
//!   construction) rather than being an unrepresentable input.
//! - The order of the returned groups -- and of elements within a group --
//!   is not specified by the Haskell docs (`Data.Equivalence.Monad` assigns
//!   class keys with no documented relation to input order). This port
//!   fixes a concrete, testable order instead: each group appears at the
//!   position of its first-occurring member, and within a group, elements
//!   keep their relative order from the input.

use indexmap::IndexMap;
use std::collections::BTreeMap;

/// A minimal path-compressed, union-by-rank union-find, private to this
/// module (see the deviation note: no union-find crate is a workspace
/// dependency).
struct UnionFind {
    parent: Vec<usize>,
    rank: Vec<usize>,
}

impl UnionFind {
    fn new() -> Self {
        UnionFind { parent: Vec::new(), rank: Vec::new() }
    }

    /// Allocate a fresh singleton class, returning its id.
    fn fresh(&mut self) -> usize {
        let id = self.parent.len();
        self.parent.push(id);
        self.rank.push(0);
        id
    }

    fn find(&mut self, x: usize) -> usize {
        if self.parent[x] != x {
            let root = self.find(self.parent[x]);
            self.parent[x] = root;
        }
        self.parent[x]
    }

    fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return;
        }
        if self.rank[ra] < self.rank[rb] {
            self.parent[ra] = rb;
        } else if self.rank[ra] > self.rank[rb] {
            self.parent[rb] = ra;
        } else {
            self.parent[rb] = ra;
            self.rank[ra] += 1;
        }
    }
}

/// `cluster` (collapsing `cluster`/`cluster'`/`cluster1`/`cluster1'`; see
/// the module deviation note).
///
/// Given `characteristics`, a function assigning each element a list of
/// "characteristics", partition `xs` into groups such that every element in
/// a group shares at least one characteristic with at least one other
/// element of that group.
pub fn cluster<A, C: Ord>(characteristics: impl Fn(&A) -> Vec<C>, xs: Vec<A>) -> Vec<Vec<A>> {
    let cs_per_elem: Vec<Vec<C>> = xs.iter().map(|a| characteristics(a)).collect();

    // Assign every distinct characteristic a union-find node, and union the
    // characteristics of each element together.
    let mut ids: BTreeMap<C, usize> = BTreeMap::new();
    let mut uf = UnionFind::new();
    let mut elem_ids: Vec<Vec<usize>> = Vec::with_capacity(cs_per_elem.len());

    for cs in cs_per_elem {
        let mut here = Vec::with_capacity(cs.len());
        for c in cs {
            let id = match ids.get(&c) {
                Some(&id) => id,
                None => {
                    let id = uf.fresh();
                    ids.insert(c, id);
                    id
                }
            };
            here.push(id);
        }
        if let Some(&first) = here.first() {
            for &id in here.iter().skip(1) {
                uf.union(first, id);
            }
        }
        elem_ids.push(here);
    }

    // Group the elements by the root of their (first) characteristic,
    // preserving first-occurrence order of groups and input order within a
    // group.
    let mut groups: IndexMap<usize, Vec<A>> = IndexMap::new();
    for (a, here) in xs.into_iter().zip(elem_ids) {
        let root = match here.first() {
            Some(&id) => uf.find(id),
            None => uf.fresh(), // no characteristics: its own singleton group
        };
        groups.entry(root).or_default().push(a);
    }
    groups.into_values().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn elements_sharing_a_characteristic_transitively_cluster_together() {
        // a: {1,2}, b: {2,3}, c: {5}, d: {4,5}, e: {9}
        // a-b share 2; c-d share 5; e shares nothing.
        let elems = [
            ('a', vec![1, 2]),
            ('b', vec![2, 3]),
            ('c', vec![5]),
            ('d', vec![4, 5]),
            ('e', vec![9]),
        ];
        let table: BTreeMap<char, Vec<i32>> = elems.iter().cloned().collect();
        let xs: Vec<char> = elems.iter().map(|(a, _)| *a).collect();

        let groups = cluster(|a: &char| table[a].clone(), xs);

        assert_eq!(groups, vec![vec!['a', 'b'], vec!['c', 'd'], vec!['e']]);
    }

    #[test]
    fn preserves_relative_order_within_a_group() {
        // All three share characteristic 1, but appear interleaved with an
        // unrelated element.
        let xs = vec![(1, vec![1]), (2, vec![42]), (3, vec![1]), (4, vec![1])];
        let table: BTreeMap<i32, Vec<i32>> = xs.iter().cloned().collect();
        let ids: Vec<i32> = xs.iter().map(|(id, _)| *id).collect();

        let groups = cluster(|a: &i32| table[a].clone(), ids);

        assert_eq!(groups, vec![vec![1, 3, 4], vec![2]]);
    }

    #[test]
    fn element_with_no_characteristics_is_its_own_group() {
        let xs = vec![1, 2, 3];
        let groups = cluster(|_: &i32| Vec::<i32>::new(), xs);
        assert_eq!(groups, vec![vec![1], vec![2], vec![3]]);
    }

    #[test]
    fn empty_input_yields_no_groups() {
        let groups: Vec<Vec<i32>> = cluster(|_: &i32| vec![0], vec![]);
        assert!(groups.is_empty());
    }

    #[test]
    fn a_single_shared_characteristic_merges_everything() {
        let xs = vec![1, 2, 3, 4];
        let groups = cluster(|_: &i32| vec!["same"], xs);
        assert_eq!(groups, vec![vec![1, 2, 3, 4]]);
    }
}
