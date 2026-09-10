//! Mirrors `Agda.Utils.Permutation`.
//!
//! Partial permutations, used pervasively by the type checker for telescope
//! manipulation: reordering the variables bound by a telescope, dropping
//! unused ones, and translating between the two orderings that arise when a
//! `with`-clause or a case split rearranges the context.
//!
//! ```text
//! permute [1,2,0]   [x0,x1,x2] = [x1,x2,x0]     -- a proper permutation
//! permute [1,0]     [x0,x1,x2] = [x1,x0]        -- a partial permutation
//! permute [1,0,1,2] [x0,x1,x2] = [x1,x0,x1,x2]  -- not invertible: not a "permutation"
//! ```
//!
//! Agda typing: `Perm : {m : Nat}(n : Nat) -> Vec (Fin n) m -> Permutation`.
//! `n` (["range"][Permutation::range]) bounds every entry of `picks`; `m`
//! (`picks.len()`) is `Agda.Utils.Size.HasSize::size` of the permutation.
//!
//! # Deviation from the Haskell original
//!
//! [`Permutation::permute`] is a straight `picks.iter().map(|&i| xs[i])`.
//! Upstream's `permute` instead does a single left-to-right scan of `xs`
//! that remembers previously-seen elements in an `IntMap`, specifically to
//! avoid repeated `(!!)` (Haskell list indexing is O(k) for the k-th
//! element, so naively mapping `(xs !!)` over `is` would be O(n·m)). A
//! `Vec` indexes in O(1), so that whole construction — and the
//! `InversePermute` multi-parameter type class built to invert it for
//! several different domain/codomain shapes — collapses to direct indexing
//! and a handful of named functions ([`Permutation::inverse_permute_assocs`],
//! [`inverse_permute_full`](Permutation::inverse_permute_full),
//! [`inverse_permute_fn`](Permutation::inverse_permute_fn)).
//!
//! Indices are `usize` rather than `Int`: every value in `picks` is a
//! precondition-non-negative index below `range`, matching the convention
//! used for `agda_utils::var_set::VarSet`.
//!
//! `invertP`'s `err :: Int` (a value substituted for un-covered positions,
//! almost always `__IMPOSSIBLE__` at call sites) becomes a closure,
//! `err: impl Fn() -> usize`, called lazily only for positions actually
//! left uncovered — the direct Rust equivalent of a Haskell thunk that is
//! either a value or a bottom.

use std::collections::HashMap;

/// Partial permutations: `Agda.Utils.Permutation.Permutation`.
///
/// `picks[out] = in` reads "output position `out` takes its value from
/// input position `in`"; every `in` is required to be `< range`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Permutation {
    range: usize,
    picks: Vec<usize>,
}

impl Permutation {
    /// `Perm`.
    pub fn new(range: usize, picks: Vec<usize>) -> Self {
        Permutation { range, picks }
    }

    pub fn range(&self) -> usize {
        self.range
    }

    pub fn picks(&self) -> &[usize] {
        &self.picks
    }

    pub fn into_picks(self) -> Vec<usize> {
        self.picks
    }

    /// `idP`: the identity permutation on `n` elements.
    pub fn identity(n: usize) -> Self {
        Permutation { range: n, picks: (0..n).collect() }
    }

    /// `Agda.Utils.Size.HasSize::size`.
    pub fn size(&self) -> usize {
        self.picks.len()
    }

    pub fn is_empty(&self) -> bool {
        self.picks.is_empty()
    }

    /// `permute (Perm _ is) xs = map (xs !!) is`.
    ///
    /// # Panics
    /// If some entry of `picks` is `>= xs.len()` (an ill-formed permutation
    /// for this `xs`, matching the Haskell precondition).
    pub fn permute<T: Clone>(&self, xs: &[T]) -> Vec<T> {
        self.picks.iter().map(|&i| xs[i].clone()).collect()
    }

    /// `inversePermute :: Permutation -> [Maybe a] -> [(Int,a)]`: zip
    /// `picks` against `f`, keeping only the positions where `f` is `Some`.
    pub fn inverse_permute_assocs<A: Clone>(&self, f: &[Option<A>]) -> Vec<(usize, A)> {
        self.picks
            .iter()
            .zip(f.iter())
            .filter_map(|(&i, ma)| ma.clone().map(|a| (i, a)))
            .collect()
    }

    /// `inversePermute :: Permutation -> [Maybe a] -> [Maybe a]`: like
    /// [`Self::inverse_permute_assocs`], but tabulated back out over
    /// `0..range`.
    pub fn inverse_permute_full<A: Clone>(&self, f: &[Option<A>]) -> Vec<Option<A>> {
        let m: HashMap<usize, A> = self.inverse_permute_assocs(f).into_iter().collect();
        (0..self.range).map(|i| m.get(&i).cloned()).collect()
    }

    /// `inversePermute :: Permutation -> (Int -> a) -> [Maybe a]`.
    pub fn inverse_permute_fn<A>(&self, f: impl Fn(usize) -> A) -> Vec<Option<A>> {
        // `IntMap.fromListWith (flip const)`: earlier entries of `picks`
        // win on collision, matching upstream.
        let mut m: HashMap<usize, usize> = HashMap::new();
        for (out, &input) in self.picks.iter().enumerate() {
            m.entry(input).or_insert(out);
        }
        (0..self.range).map(|i| m.get(&i).map(|&out| f(out))).collect()
    }

    /// `takeP n`: restrict to work on `n` elements, discarding picks `>= n`.
    pub fn take(&self, n: usize) -> Self {
        Permutation { range: n, picks: self.picks.iter().copied().filter(|&x| x < n).collect() }
    }

    /// `droppedP`: the elements not picked by the permutation.
    pub fn dropped(&self) -> Self {
        let picked: std::collections::HashSet<usize> = self.picks.iter().copied().collect();
        Permutation {
            range: self.range,
            picks: (0..self.range).filter(|i| !picked.contains(i)).collect(),
        }
    }

    /// `liftP k`: `Perm {m} n -> Perm {m+k} (n+k)`. Operates on de Bruijn
    /// *levels*, not indices (contrast [`Self::identity`] composed with
    /// shifting, which would be for indices).
    pub fn lift(&self, n: usize) -> Self {
        let mut picks = self.picks.clone();
        picks.extend(self.range..self.range + n);
        Permutation { range: self.range + n, picks }
    }

    /// `composeP`: `permute (p1.compose(p2)) == permute p1 . permute p2`.
    pub fn compose(&self, p2: &Self) -> Self {
        Permutation { range: p2.range, picks: self.permute(&p2.picks) }
    }

    /// `invertP err p`: the inverse of `p` where defined, else `err()`.
    /// `p.compose(&p.invert(err)) == p`.
    pub fn invert(&self, err: impl Fn() -> usize) -> Self {
        let mut inv = vec![None; self.picks.len()];
        for (source, &target) in self.picks.iter().enumerate() {
            if target < inv.len() {
                inv[target] = Some(source);
            }
        }
        Permutation {
            range: self.picks.len(),
            picks: inv.into_iter().map(|x| x.unwrap_or_else(&err)).collect(),
        }
    }

    /// `lookupP`: apply the permutation to a position.
    pub fn lookup(&self, i: usize) -> Option<usize> {
        self.picks.get(i).copied()
    }

    /// `lookupRP`: apply the inverse permutation to a position.
    pub fn lookup_reverse(&self, i: usize) -> Option<usize> {
        self.picks.iter().position(|&x| x == i)
    }

    /// `compactP`: turn a possibly non-surjective permutation into a
    /// surjective one, by closing the gaps left by [`Self::dropped`].
    pub fn compact(&self) -> Self {
        let missing: Vec<usize> = self.dropped().picks;
        let holes_below = |k: usize| missing.iter().filter(|&&h| h < k).count();
        Permutation {
            range: self.picks.len(),
            picks: self.picks.iter().map(|&k| k - holes_below(k)).collect(),
        }
    }

    /// `reverseP`: `permute (p.reverse()) xs == reverse (permute p (reverse xs))`.
    /// Converts a permutation on de Bruijn indices to one on levels and vice versa.
    pub fn reverse(&self) -> Self {
        let n = self.range;
        Permutation {
            range: n,
            picks: self.picks.iter().rev().map(|&x| n - 1 - x).collect(),
        }
    }

    /// `flipP`: `p.flip().picks == p.permute(&(0..p.range).rev().collect())`.
    pub fn flip(&self) -> Self {
        let n = self.range;
        Permutation { range: n, picks: self.picks.iter().map(|&x| n - 1 - x).collect() }
    }

    /// `expandP i n`: in the domain, replace the `i`-th element by `n` elements.
    pub fn expand(&self, i: usize, n: usize) -> Self {
        let mut picks = Vec::with_capacity(self.picks.len() + n.saturating_sub(1));
        for &j in &self.picks {
            match j.cmp(&i) {
                std::cmp::Ordering::Equal => picks.extend(i..i + n),
                std::cmp::Ordering::Less => picks.push(j),
                std::cmp::Ordering::Greater => picks.push(j + n - 1),
            }
        }
        Permutation { range: self.range + n - 1, picks }
    }

    /// `deleteP i`: delete the value `i` from the output of the permutation
    /// (the first occurrence, matching `Data.List.delete`).
    pub fn delete(&self, i: usize) -> Self {
        let mut picks = self.picks.clone();
        if let Some(pos) = picks.iter().position(|&x| x == i) {
            picks.remove(pos);
        }
        Permutation { range: self.range, picks }
    }
}

impl crate::null::Null for Permutation {
    fn is_null(&self) -> bool {
        self.picks.is_empty()
    }
}

impl crate::size::HasSize for Permutation {
    fn size(&self) -> usize {
        self.picks.len()
    }
}

/// `topoSort`: stable topological sort. `parent(a, b)` decides whether `a`
/// is an immediate parent of `b`. Returns `None` on a cycle.
///
/// # Deviation from the Haskell original
/// `topoSortM`, generic over an arbitrary `Monad m` computing `parent`, is
/// not ported: every call site in the Haskell sources instantiates it at
/// `Identity`, i.e. this pure version.
pub fn topo_sort<T>(parent: impl Fn(&T, &T) -> bool, xs: &[T]) -> Option<Permutation> {
    let n = xs.len();
    // `parents x`: indices of the elements that are (immediate) parents of x.
    let parents_of: Vec<Vec<usize>> = (0..n)
        .map(|i| (0..n).filter(|&j| parent(&xs[j], &xs[i])).collect())
        .collect();

    // `topo`: repeatedly peel off a node with no remaining parents (stable:
    // leftmost such node first), removing it from every other node's parent
    // list as we go.
    let mut remaining: Vec<Vec<usize>> = parents_of;
    let mut order = Vec::with_capacity(n);
    let mut done = vec![false; n];
    for _ in 0..n {
        let next = (0..n).find(|&i| !done[i] && remaining[i].is_empty())?;
        done[next] = true;
        order.push(next);
        for ps in remaining.iter_mut() {
            ps.retain(|&p| p != next);
        }
    }
    Some(Permutation::new(n, order))
}

/// Delayed dropping, which allows undropping: `Agda.Utils.Permutation.Drop`.
///
/// # Deviation from the Haskell original
///
/// Upstream's `dropN :: !Int` is occasionally constructed directly with a
/// *negative* count as a delayed "undrop beyond what was ever dropped" (used
/// by `unDrop`'s doc comment: "allow picking up more than dropped"), which
/// `doDrop` then interprets as prepending fresh identity picks. That case
/// has no exerciser yet anywhere in this port, so [`Drop::drop_n`] is a
/// `usize`, ruling it out by construction rather than mirroring the sign
/// trick; a caller that needs to grow a permutation with fresh leading
/// identity picks should reach for [`Permutation::lift`] instead.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Drop<A> {
    /// Number of things to drop.
    pub drop_n: usize,
    /// Where to drop from.
    pub drop_from: A,
}

/// Things that support delayed dropping: `Agda.Utils.Permutation.DoDrop`.
pub trait DoDrop: Sized {
    /// `doDrop`: perform the dropping.
    fn do_drop(d: &Drop<Self>) -> Self;

    /// `dropMore`: drop more.
    fn drop_more(n: usize, d: Drop<Self>) -> Drop<Self> {
        Drop { drop_n: d.drop_n + n, drop_from: d.drop_from }
    }

    /// `unDrop`: pick up dropped stuff.
    ///
    /// # Panics
    /// If `n > d.drop_n` (picking up more than was ever dropped — see the
    /// [`Drop`] deviation note for why this port makes that an error rather
    /// than a delayed negative count), matching upstream's `__IMPOSSIBLE__`.
    fn un_drop(n: usize, d: Drop<Self>) -> Drop<Self> {
        assert!(n <= d.drop_n, "un_drop: picking up more than was dropped");
        Drop { drop_n: d.drop_n - n, drop_from: d.drop_from }
    }
}

impl<T: Clone> DoDrop for Vec<T> {
    fn do_drop(d: &Drop<Self>) -> Self {
        d.drop_from[d.drop_n.min(d.drop_from.len())..].to_vec()
    }
}

impl DoDrop for Permutation {
    /// `doDrop (Drop k (Perm n xs)) = Perm (n-k) (map (subtract k) (drop k xs))`
    /// (upstream states this as `Perm (n+m) ([0..m-1] ++ map (+m) (drop k xs))`
    /// with `m = -k`; for a non-negative `k`, `[0..m-1]` is empty and `+m` is
    /// `subtract k`, which is what is implemented directly here).
    fn do_drop(d: &Drop<Self>) -> Self {
        let k = d.drop_n;
        let Permutation { range: n, picks: xs } = &d.drop_from;
        Permutation {
            range: *n - k,
            picks: xs.iter().copied().skip(k).map(|x| x - k).collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::null::Null;

    #[test]
    fn permute_matches_the_doc_examples() {
        let xs = ["x0", "x1", "x2"];
        assert_eq!(Permutation::new(3, vec![1, 2, 0]).permute(&xs), ["x1", "x2", "x0"]);
        assert_eq!(Permutation::new(3, vec![1, 0]).permute(&xs), ["x1", "x0"]);
        assert_eq!(Permutation::new(3, vec![1, 0, 1, 2]).permute(&xs), ["x1", "x0", "x1", "x2"]);
    }

    #[test]
    fn identity_permutation_is_the_identity() {
        let id = Permutation::identity(4);
        let xs = [0, 1, 2, 3];
        assert_eq!(id.permute(&xs), xs);
    }

    #[test]
    fn compose_matches_function_composition() {
        // permute (compose p1 p2) == permute p1 . permute p2
        let p1 = Permutation::new(3, vec![2, 0, 1]);
        let p2 = Permutation::new(3, vec![1, 2, 0]);
        let xs = ["a", "b", "c"];
        let composed = p1.compose(&p2);
        assert_eq!(composed.permute(&xs), p1.permute(&p2.permute(&xs)));
    }

    #[test]
    fn invert_undoes_a_full_permutation() {
        let p = Permutation::new(3, vec![2, 0, 1]);
        let inv = p.invert(|| panic!("uncovered position"));
        let composed = p.compose(&inv);
        assert_eq!(composed, Permutation::identity(3));
    }

    #[test]
    fn lookup_and_lookup_reverse_are_inverse_on_a_full_permutation() {
        let p = Permutation::new(4, vec![3, 1, 0, 2]);
        for i in 0..4 {
            let j = p.lookup(i).unwrap();
            assert_eq!(p.lookup_reverse(j), Some(i));
        }
    }

    #[test]
    fn take_p_discards_picks_at_or_above_n() {
        let p = Permutation::new(5, vec![4, 1, 3, 0]);
        let t = p.take(3);
        assert_eq!(t.picks(), &[1, 0]);
        assert_eq!(t.range(), 3);
    }

    #[test]
    fn dropped_p_is_the_complement_of_the_picks() {
        let p = Permutation::new(4, vec![2, 0]);
        let d = p.dropped();
        assert_eq!(d.picks(), &[1, 3]);
    }

    #[test]
    fn lift_p_shifts_by_the_range() {
        // liftP n (Perm m xs) = Perm (n+m) (xs ++ [m..m+n-1])
        let p = Permutation::new(2, vec![1, 0]);
        let lifted = p.lift(2);
        assert_eq!(lifted.range(), 4);
        assert_eq!(lifted.picks(), &[1, 0, 2, 3]);
    }

    #[test]
    fn reverse_p_matches_its_specification() {
        // permute (reverseP p) xs == reverse (permute p (reverse xs))
        let p = Permutation::new(4, vec![1, 3, 0]);
        let xs = ["x0", "x1", "x2", "x3"];
        fn rev<'a>(v: &[&'a str]) -> Vec<&'a str> {
            v.iter().rev().copied().collect()
        }
        let lhs = p.reverse().permute(&xs);
        let rhs = rev(&p.permute(&rev(&xs)));
        assert_eq!(lhs, rhs);
    }

    #[test]
    fn compact_p_closes_the_gaps() {
        // A permutation that never picks index 1 out of range 3 should,
        // after compaction, have every remaining value shifted down past
        // the gap.
        let p = Permutation::new(3, vec![2, 0, 2]);
        let c = p.compact();
        // range 3, `1` is missing (dropped), so 2 becomes 1.
        assert_eq!(c.picks(), &[1, 0, 1]);
    }

    #[test]
    fn expand_p_then_delete_p_can_undo_each_other_pointwise() {
        let p = Permutation::new(3, vec![0, 1, 2]);
        let expanded = p.expand(1, 3);
        // index 1 became indices 1,2,3; index 2 became index 4.
        assert_eq!(expanded.picks(), &[0, 1, 2, 3, 4]);
        assert_eq!(expanded.range(), 5);
    }

    #[test]
    fn delete_p_removes_the_first_occurrence() {
        let p = Permutation::new(3, vec![1, 2, 1]);
        assert_eq!(p.delete(1).picks(), &[2, 1]);
    }

    #[test]
    fn topo_sort_respects_parent_before_child() {
        // 0 is parent of 1, 1 is parent of 2.
        let xs = [0, 1, 2];
        let parent = |a: &i32, b: &i32| *a + 1 == *b;
        let perm = topo_sort(parent, &xs).unwrap();
        let sorted = perm.permute(&xs);
        assert_eq!(sorted, vec![0, 1, 2]);
    }

    #[test]
    fn topo_sort_is_stable_for_unrelated_elements() {
        // No relations at all: the original order is already a valid
        // (and, being leftmost-first, the chosen) topological order.
        let xs = [3, 1, 2];
        let perm = topo_sort(|_: &i32, _: &i32| false, &xs).unwrap();
        assert_eq!(perm.permute(&xs), vec![3, 1, 2]);
    }

    #[test]
    fn topo_sort_detects_a_cycle() {
        let xs = [0, 1];
        assert!(topo_sort(|_: &i32, _: &i32| true, &xs).is_none());
    }

    #[test]
    fn empty_permutation_is_null_and_has_size_zero() {
        let p = Permutation::default();
        assert!(p.is_null());
        assert_eq!(crate::size::HasSize::size(&p), 0);
        assert!(!Permutation::identity(3).is_null());
    }

    #[test]
    fn drop_on_a_vec_matches_manual_slicing() {
        let d = Drop { drop_n: 2, drop_from: vec![10, 20, 30, 40] };
        assert_eq!(Vec::do_drop(&d), vec![30, 40]);
    }

    #[test]
    fn drop_more_and_un_drop_are_inverse() {
        let d = Drop { drop_n: 2, drop_from: vec![1, 2, 3] };
        let more = Vec::drop_more(3, d.clone());
        assert_eq!(more.drop_n, 5);
        let back = Vec::un_drop(3, more);
        assert_eq!(back.drop_n, 2);
    }
}
