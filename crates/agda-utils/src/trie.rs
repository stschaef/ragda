//! Mirrors `Agda.Utils.Trie`.
//!
//! A finite map from `[K]` (paths of keys) to `V`, used for the scope
//! checker's qualified-name tables and for benchmark account keys (both index
//! by a sequence of `Symbol`s).
//!
//! # Deviation from the Haskell original
//!
//! Upstream builds each level on `Data.Map.Strict`, a balanced binary tree
//! that yields ascending-order traversal for free. We use
//! [`BTreeMap`](std::collections::BTreeMap) for the same reason (`K: Ord`,
//! sorted iteration, no extra dependency), so the two implementations have
//! matching asymptotics level-by-level. Upstream's node value is
//! `Agda.Utils.Maybe.Strict`'s strict `Maybe`, used purely to make `Trie`
//! strict in `V`; Rust has no laziness to opt out of, so we use `Option<V>`
//! directly.
//!
//! Upstream documents (and we preserve) a known wart: [`Trie::delete`] and
//! [`Trie::adjust`] do not clean up subtries that become empty, so two tries
//! can be *extensionally* equal (agree on [`Trie::lookup`] everywhere) while
//! differing structurally. We therefore do not derive `PartialEq`/`Eq` for
//! [`Trie`] — see [`Trie::is_empty`] for the extensional notion of emptiness
//! instead, and note that no operation here depends on structural equality.
//!
//! `valueAt` upstream is a van Laarhoven lens (`Lens' (Trie k v) (Maybe v)`)
//! so it composes with the rest of Agda's lens library. We have no lens
//! library in this crate; [`Trie::value_at`] (get) and [`Trie::set_value_at`]
//! (set) are the two halves of that lens as ordinary methods.
//!
//! [`Trie::filter`] and [`Trie::map_sub_tries`] consume `self` by value
//! rather than borrowing, so they need no `V: Clone` bound; this is a minor
//! signature deviation (upstream's `filter`/values are always
//! non-destructively shared via the GC) with no behavioural difference.

use std::cmp::Ordering;
use std::collections::BTreeMap;

/// A finite map from key-paths `&[K]` to values `V`.
///
/// Every node holds an optional value for the path leading to it, plus a map
/// of one-step extensions to child subtries.
#[derive(Clone, Debug)]
pub struct Trie<K: Ord, V> {
    value: Option<V>,
    children: BTreeMap<K, Trie<K, V>>,
}

impl<K: Ord, V> Default for Trie<K, V> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<K: Ord + Clone, V> Trie<K, V> {
    /// The empty trie.
    pub fn empty() -> Self {
        Trie {
            value: None,
            children: BTreeMap::new(),
        }
    }

    /// Is this trie extensionally empty, i.e. does [`Trie::lookup`] return
    /// `None` for every path?
    ///
    /// This is *not* the same as having no children: `delete`/`adjust` can
    /// leave behind childless-but-value-less or value-less-but-nonempty
    /// subtries. See the module-level deviation note.
    pub fn is_empty(&self) -> bool {
        self.value.is_none() && self.children.values().all(Trie::is_empty)
    }

    /// A trie mapping exactly `path` to `value`.
    pub fn singleton(path: &[K], value: V) -> Self {
        match path.split_first() {
            None => Trie {
                value: Some(value),
                children: BTreeMap::new(),
            },
            Some((k, ks)) => {
                let mut children = BTreeMap::new();
                children.insert(k.clone(), Self::singleton(ks, value));
                Trie {
                    value: None,
                    children,
                }
            }
        }
    }

    /// A trie mapping every prefix of `path` (`path` itself included) to
    /// `value`.
    pub fn every_prefix(path: &[K], value: V) -> Self
    where
        V: Clone,
    {
        match path.split_first() {
            None => Trie {
                value: Some(value),
                children: BTreeMap::new(),
            },
            Some((k, ks)) => {
                let mut children = BTreeMap::new();
                children.insert(k.clone(), Self::every_prefix(ks, value.clone()));
                Trie {
                    value: Some(value),
                    children,
                }
            }
        }
    }

    /// Prefix every key in `self` by the path `prefix`.
    pub fn prefix_by(mut self, prefix: &[K]) -> Self {
        match prefix.split_first() {
            None => self,
            Some((k, ks)) => {
                self = self.prefix_by(ks);
                let mut children = BTreeMap::new();
                children.insert(k.clone(), self);
                Trie {
                    value: None,
                    children,
                }
            }
        }
    }

    /// Left-biased union: `union(self, other) == union_with(|new, _old| new, self, other)`.
    pub fn union(self, other: Self) -> Self {
        self.union_with(&|new, _old| new, other)
    }

    /// Pointwise union, combining colliding values as `f(self_value,
    /// other_value)`.
    pub fn union_with(self, f: &impl Fn(V, V) -> V, other: Self) -> Self {
        let value = match (self.value, other.value) {
            (Some(a), Some(b)) => Some(f(a, b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        let mut children = self.children;
        for (k, t2) in other.children {
            let merged = match children.remove(&k) {
                Some(t1) => t1.union_with(f, t2),
                None => t2,
            };
            children.insert(k, merged);
        }
        Trie { value, children }
    }

    /// Insert `value` at `path`, overwriting any existing value there.
    ///
    /// `insert(path, v, t) == insert_with(|new, _old| new, path, v, t)`.
    pub fn insert(self, path: &[K], value: V) -> Self {
        Self::singleton(path, value).union(self)
    }

    /// Insert `value` at `path`, combining with any existing value as `f
    /// (new, old)`.
    pub fn insert_with(self, f: &impl Fn(V, V) -> V, path: &[K], value: V) -> Self {
        Self::singleton(path, value).union_with(f, self)
    }

    /// Build a trie from a list of path/value pairs; later entries win ties,
    /// matching `Data.List.foldl`'s left-to-right processing order upstream.
    pub fn from_list(entries: impl IntoIterator<Item = (Vec<K>, V)>) -> Self {
        entries
            .into_iter()
            .fold(Self::empty(), |t, (ks, v)| t.insert(&ks, v))
    }

    /// Delete the value at `path`, leaving the rest of the trie intact.
    ///
    /// May leave a non-canonical (extensionally-but-not-structurally empty)
    /// subtrie behind; see the module-level deviation note.
    pub fn delete(self, path: &[K]) -> Self {
        self.adjust(path, |_| None)
    }

    /// Adjust the value at `path` with `f`, leaving the rest of the trie
    /// intact. If `path` names a subtrie that does not exist, `self` is
    /// returned unchanged (`f` is not called).
    pub fn adjust(mut self, path: &[K], f: impl FnOnce(Option<V>) -> Option<V>) -> Self {
        match path.split_first() {
            None => {
                self.value = f(self.value);
                self
            }
            Some((k, ks)) => {
                if let Some(sub) = self.children.remove(k) {
                    self.children.insert(k.clone(), sub.adjust(ks, f));
                }
                self
            }
        }
    }

    /// Look up the value at `path`, if any.
    pub fn lookup(&self, path: &[K]) -> Option<&V> {
        match path.split_first() {
            None => self.value.as_ref(),
            Some((k, ks)) => self.children.get(k).and_then(|t| t.lookup(ks)),
        }
    }

    /// Is `path` present in the trie?
    pub fn member(&self, path: &[K]) -> bool {
        self.lookup(path).is_some()
    }

    /// Collect the values along every prefix of `path`, from the root
    /// downward.
    pub fn lookup_path(&self, path: &[K]) -> Vec<&V> {
        let mut out = Vec::new();
        self.lookup_path_into(path, &mut out);
        out
    }

    fn lookup_path_into<'a>(&'a self, path: &[K], out: &mut Vec<&'a V>) {
        out.extend(self.value.as_ref());
        if let Some((k, ks)) = path.split_first() {
            if let Some(sub) = self.children.get(k) {
                sub.lookup_path_into(ks, out);
            }
        }
    }

    /// The subtrie rooted at `path` (the empty trie if `path` is absent).
    pub fn lookup_trie(&self, path: &[K]) -> Trie<K, V>
    where
        V: Clone,
    {
        match path.split_first() {
            None => self.clone(),
            Some((k, ks)) => match self.children.get(k) {
                Some(sub) => sub.lookup_trie(ks),
                None => Trie::empty(),
            },
        }
    }

    /// Convert to an ascending list of path/value pairs: ascending on `K` at
    /// each level, and a node's own value (if any) before its children's.
    pub fn to_list(&self) -> Vec<(Vec<K>, &V)> {
        self.to_ascending_list()
    }

    /// Alias for [`Trie::to_list`], for parity with the Haskell name.
    pub fn to_ascending_list(&self) -> Vec<(Vec<K>, &V)> {
        let mut out = Vec::new();
        self.to_ascending_list_into(&mut Vec::new(), &mut out);
        out
    }

    fn to_ascending_list_into<'a>(&'a self, prefix: &mut Vec<K>, out: &mut Vec<(Vec<K>, &'a V)>) {
        if let Some(v) = &self.value {
            out.push((prefix.clone(), v));
        }
        for (k, t) in &self.children {
            prefix.push(k.clone());
            t.to_ascending_list_into(prefix, out);
            prefix.pop();
        }
    }

    /// Convert to a list where subtries at the same level are ordered by
    /// `cmp` applied to their own values (a valueless subtrie sorts before a
    /// valued one, matching upstream).
    pub fn to_list_ordered_by(&self, cmp: &impl Fn(&V, &V) -> Ordering) -> Vec<(Vec<K>, &V)> {
        let mut out = Vec::new();
        self.to_list_ordered_by_into(cmp, &mut Vec::new(), &mut out);
        out
    }

    fn to_list_ordered_by_into<'a>(
        &'a self,
        cmp: &impl Fn(&V, &V) -> Ordering,
        prefix: &mut Vec<K>,
        out: &mut Vec<(Vec<K>, &'a V)>,
    ) {
        if let Some(v) = &self.value {
            out.push((prefix.clone(), v));
        }
        let mut children: Vec<(&K, &Trie<K, V>)> = self.children.iter().collect();
        children.sort_by(|(_, a), (_, b)| match (&a.value, &b.value) {
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (None, None) => Ordering::Equal,
            (Some(x), Some(y)) => cmp(x, y),
        });
        for (k, t) in children {
            prefix.push(k.clone());
            t.to_list_ordered_by_into(cmp, prefix, out);
            prefix.pop();
        }
    }

    /// Create new values from entire subtries. Almost, but not quite,
    /// comonad `extend`.
    pub fn map_sub_tries<W>(self, f: &impl Fn(&Trie<K, V>) -> Option<W>) -> Trie<K, W> {
        let value = f(&self);
        let children = self
            .children
            .into_iter()
            .map(|(k, t)| (k, t.map_sub_tries(f)))
            .collect();
        Trie { value, children }
    }

    /// Keep only the values satisfying `p`, dropping subtries that become
    /// (structurally) empty as a result.
    pub fn filter(self, p: &impl Fn(&V) -> bool) -> Trie<K, V> {
        let value = self.value.filter(|v| p(v));
        let children = self
            .children
            .into_iter()
            .map(|(k, t)| (k, t.filter(p)))
            .filter(|(_, t)| !t.is_empty())
            .collect();
        Trie { value, children }
    }

    /// Get the value at `path` (the "get" half of upstream's `valueAt`
    /// lens).
    pub fn value_at(&self, path: &[K]) -> Option<&V> {
        self.lookup(path)
    }

    /// Set the value at `path` to `value`, deleting it on `None` (the "set"
    /// half of upstream's `valueAt` lens).
    pub fn set_value_at(self, path: &[K], value: Option<V>) -> Self {
        match value {
            None => self.delete(path),
            Some(v) => self.insert(path, v),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn t(entries: &[(&[char], i32)]) -> Trie<char, i32> {
        Trie::from_list(entries.iter().map(|(k, v)| (k.to_vec(), *v)))
    }

    #[test]
    fn empty_trie_is_empty_and_has_no_values() {
        let t: Trie<char, i32> = Trie::empty();
        assert!(t.is_empty());
        assert_eq!(t.lookup(&[]), None);
        assert_eq!(t.lookup(&['a']), None);
    }

    #[test]
    fn singleton_maps_exactly_one_path() {
        let t = Trie::singleton(&['a', 'b'], 1);
        assert_eq!(t.lookup(&['a', 'b']), Some(&1));
        assert_eq!(t.lookup(&['a']), None);
        assert_eq!(t.lookup(&[]), None);
        assert!(!t.is_empty());
    }

    #[test]
    fn every_prefix_maps_all_prefixes_to_the_same_value() {
        let t = Trie::every_prefix(&['a', 'b', 'c'], 42);
        assert_eq!(t.lookup(&[]), Some(&42));
        assert_eq!(t.lookup(&['a']), Some(&42));
        assert_eq!(t.lookup(&['a', 'b']), Some(&42));
        assert_eq!(t.lookup(&['a', 'b', 'c']), Some(&42));
        assert_eq!(t.lookup(&['a', 'b', 'c', 'd']), None);
    }

    #[test]
    fn insert_overwrites_and_union_is_left_biased() {
        let t = Trie::singleton(&['a'], 1).insert(&['a'], 2);
        assert_eq!(t.lookup(&['a']), Some(&2));

        let left = Trie::singleton(&['a'], 1);
        let right = Trie::singleton(&['a'], 2);
        assert_eq!(left.union(right).lookup(&['a']), Some(&1));
    }

    #[test]
    fn union_with_combines_colliding_values() {
        let left = Trie::singleton(&['a'], 10);
        let right = Trie::singleton(&['a'], 5).insert(&['b'], 1);
        let merged = left.union_with(&|a, b| a + b, right);
        assert_eq!(merged.lookup(&['a']), Some(&15));
        assert_eq!(merged.lookup(&['b']), Some(&1));
    }

    #[test]
    fn insert_with_combines_new_and_old() {
        let t = Trie::singleton(&['a'], 10).insert_with(&|new, old| new + old, &['a'], 5);
        assert_eq!(t.lookup(&['a']), Some(&15));
    }

    #[test]
    fn from_list_lets_later_entries_win() {
        let t: Trie<char, i32> = Trie::from_list(vec![
            (vec!['a'], 1),
            (vec!['a'], 2),
            (vec!['b'], 3),
        ]);
        assert_eq!(t.lookup(&['a']), Some(&2));
        assert_eq!(t.lookup(&['b']), Some(&3));
    }

    #[test]
    fn delete_removes_the_value_but_can_leave_a_noncanonical_subtrie() {
        let trie = Trie::singleton(&['a', 'b'], 1);
        let deleted = trie.delete(&['a', 'b']);
        assert_eq!(deleted.lookup(&['a', 'b']), None);
        // Extensionally empty ...
        assert!(deleted.is_empty());
        // ... but the module-level deviation note (matching upstream) says
        // this need not be structurally the same as `Trie::empty()`: it still
        // has an 'a' child pointing at a valueless leaf.
        assert_eq!(deleted.lookup(&['a']), None);
    }

    #[test]
    fn adjust_on_a_missing_path_is_a_no_op() {
        let trie = Trie::singleton(&['a'], 1);
        let same = trie.clone().adjust(&['x', 'y'], |_| Some(99));
        assert_eq!(same.lookup(&['a']), Some(&1));
        assert_eq!(same.lookup(&['x', 'y']), None);
    }

    #[test]
    fn member_matches_lookup() {
        let trie = Trie::singleton(&['a'], 1);
        assert!(trie.member(&['a']));
        assert!(!trie.member(&['b']));
    }

    #[test]
    fn lookup_path_collects_values_along_the_way() {
        // `every_prefix` gives every one of [], ['a'], ['a', 'b'] the value
        // 1 (root included), then `insert` adds ['a', 'b', 'c'] = 2.
        let trie = Trie::every_prefix(&['a', 'b'], 1).insert(&['a', 'b', 'c'], 2);
        let vs: Vec<i32> = trie.lookup_path(&['a', 'b', 'c']).into_iter().copied().collect();
        assert_eq!(vs, vec![1, 1, 1, 2]);
    }

    #[test]
    fn lookup_trie_returns_the_subtrie_or_empty() {
        let trie = t(&[(&['a', 'b'], 1), (&['a', 'c'], 2)]);
        let sub = trie.lookup_trie(&['a']);
        assert_eq!(sub.lookup(&['b']), Some(&1));
        assert_eq!(sub.lookup(&['c']), Some(&2));
        assert!(trie.lookup_trie(&['z']).is_empty());
    }

    #[test]
    fn to_ascending_list_is_sorted_by_key() {
        // No `every_prefix` here, so the root itself carries no value and
        // doesn't show up as an extra `([], _)` entry.
        let trie = t(&[(&['b'], 0), (&['a'], 1), (&['c'], 2)]);
        let list: Vec<(Vec<char>, i32)> = trie.to_ascending_list().into_iter().map(|(k, v)| (k, *v)).collect();
        assert_eq!(
            list,
            vec![
                (vec!['a'], 1),
                (vec!['b'], 0),
                (vec!['c'], 2),
            ]
        );
    }

    #[test]
    fn to_ascending_list_orders_parent_before_child() {
        let trie = Trie::singleton(&['a'], 1).insert(&['a', 'b'], 2);
        let list: Vec<Vec<char>> = trie.to_ascending_list().into_iter().map(|(k, _)| k).collect();
        assert_eq!(list, vec![vec!['a'], vec!['a', 'b']]);
    }

    #[test]
    fn to_list_ordered_by_sorts_siblings_by_value() {
        let trie = t(&[(&['a'], 3), (&['b'], 1), (&['c'], 2)]);
        let order: Vec<char> = trie
            .to_list_ordered_by(&|a: &i32, b: &i32| a.cmp(b))
            .into_iter()
            .map(|(k, _)| k[0])
            .collect();
        assert_eq!(order, vec!['b', 'c', 'a']);
    }

    #[test]
    fn map_sub_tries_can_summarise_each_subtrie() {
        let trie = t(&[(&['a'], 1), (&['a'], 1)]).insert(&['a', 'x'], 5);
        // Count values reachable from each subtrie.
        fn count(t: &Trie<char, i32>) -> usize {
            (t.value.is_some() as usize) + t.children.values().map(count).sum::<usize>()
        }
        let counts = trie.map_sub_tries(&|sub| Some(count(sub)));
        assert_eq!(counts.lookup(&[]), Some(&2));
        assert_eq!(counts.lookup(&['a']), Some(&2));
        assert_eq!(counts.lookup(&['a', 'x']), Some(&1));
    }

    #[test]
    fn filter_drops_values_and_empty_subtries() {
        let trie = t(&[(&['a'], 1), (&['b'], 2), (&['a', 'x'], 3)]);
        let filtered = trie.filter(&|v| *v % 2 == 0);
        assert_eq!(filtered.lookup(&['b']), Some(&2));
        assert_eq!(filtered.lookup(&['a']), None);
        assert_eq!(filtered.lookup(&['a', 'x']), None);
    }

    #[test]
    fn value_at_and_set_value_at_form_a_get_set_lens() {
        let trie: Trie<char, i32> = Trie::empty();
        let trie = trie.set_value_at(&['a'], Some(1));
        assert_eq!(trie.value_at(&['a']), Some(&1));
        let trie = trie.set_value_at(&['a'], None);
        assert_eq!(trie.value_at(&['a']), None);
        assert!(trie.is_empty());
    }

    #[test]
    fn prefix_by_shifts_the_whole_trie_down() {
        let trie = t(&[(&['x'], 1), (&['y'], 2)]).prefix_by(&['a', 'b']);
        assert_eq!(trie.lookup(&['a', 'b', 'x']), Some(&1));
        assert_eq!(trie.lookup(&['a', 'b', 'y']), Some(&2));
        assert_eq!(trie.lookup(&['x']), None);
    }
}
