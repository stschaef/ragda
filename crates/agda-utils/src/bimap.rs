//! Mirrors `Agda.Utils.BiMap`.
//!
//! A finite map from `K` to `V` that also supports fast lookup in the
//! opposite direction for values that carry a *tag*: `V`'s [`HasTag::tag`]
//! extracts an optional `Tag`, and [`BiMap`] keeps a second map from `Tag`
//! back to `K` alongside the forward one. Used, for instance, to key modules
//! by content hash while still being able to look a module up by name.
//!
//! # The tag invariant
//!
//! [`HasTag::tag`] need not be injective on all of `V`; it only needs to be
//! injective on the *values actually stored* in a given [`BiMap`]. Every
//! [`BiMap`] must satisfy [`BiMap::invariant`]: the back-map is exactly the
//! image of the forward map under `tag`, restricted to values that have one.
//! Mutating operations below only maintain this when their documented
//! precondition holds (no two distinct keys may map to values with the same,
//! defined, tag) — exactly as upstream, which does not check the
//! precondition at runtime either (its `xPrecondition` functions exist for
//! the property-based test suite, not for production code). Per
//! `PORTING.md`'s "port the invariants, not just the types" rule, we port the
//! invariant as [`BiMap::invariant`] (a predicate, mirroring upstream's
//! `biMapInvariant`) plus tests that exercise it, rather than trying to make
//! ill-formed `BiMap`s unrepresentable — doing the latter would mean
//! rejecting *every* insertion up front with an O(n) scan, which upstream
//! deliberately does not pay for on the hot path.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream's `alterM`/`catchImpossibleJust`-style monadic generality
//!   (`alterM :: Monad m => (Maybe v -> m (Maybe v)) -> ...`) is not ported;
//!   we only need the pure case, so [`BiMap::alter`] takes a plain
//!   `FnOnce(Option<V>) -> Option<V>`.
//! * Individual `xPrecondition` predicates (`insertPrecondition`,
//!   `alterPrecondition`, `unionPrecondition`, `fromListPrecondition`, ...)
//!   are not ported one-for-one: upstream uses them only to state QuickCheck
//!   properties. [`BiMap::invariant`] checks the same underlying property
//!   (tag injectivity + back-map agreement) after the fact, which is what our
//!   tests use instead.
//! * `map_with_key` and `map_with_key_fixed_tags` take `self` by value rather
//!   than borrowing, so they need no `V: Clone` bound; this is a Rust
//!   ergonomics choice with no behavioural difference (upstream's values are
//!   shared, not copied, so "consuming" is not observable there).
//! * [`BiMap::from_distinct_ascending_lists`] does not exploit the
//!   ascending/distinct precondition the way upstream's
//!   `Map.fromDistinctAscList` does (`O(n)` there via zipper construction);
//!   `BTreeMap`'s `FromIterator` is always `O(n log n)`. Correctness is
//!   unaffected; only the asymptotic promise in the name is not honoured
//!   in this Rust build. Revisit if this ever shows up in a profile.
//! * [`BiMap::from_list`] preserves upstream's *actual* runtime behaviour
//!   (`List.foldr (uncurry insert) empty`, under which the first, not the
//!   last, entry for a repeated key wins) even though upstream's own haddock
//!   comment claims the opposite ("later entries take precedence") — that
//!   comment looks copy-pasted from `Data.Map.fromList`'s doc and does not
//!   match the `foldr`-based implementation actually given. We match the
//!   code, not the comment; see the unit test
//!   `from_list_lets_the_first_entry_for_a_key_win` for a worked example.

use crate::impossible;
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// Types with a partial injection into a tag type.
///
/// [`HasTag::tag`] need not be injective on all of `Self`; each [`BiMap`]
/// operation states (in its own doc comment) the set of values for which it
/// must be injective for that operation to preserve [`BiMap::invariant`].
pub trait HasTag {
    /// The type `Self` is (partially) tagged by.
    type Tag;

    /// This value's tag, if it has one.
    fn tag(&self) -> Option<Self::Tag>;
}

/// A finite map from `K` to `V`, with fast reverse lookup from `V`'s tag back
/// to `K` for values that have one.
///
/// Every value of this type is expected to satisfy [`BiMap::invariant`]; see
/// the module-level documentation for what that means and how it is
/// maintained.
#[derive(Clone, Debug)]
pub struct BiMap<K, V: HasTag>
where
    K: Ord,
    V::Tag: Ord,
{
    there: BTreeMap<K, V>,
    back: BTreeMap<V::Tag, K>,
}

impl<K: Ord + Clone, V: HasTag> Default for BiMap<K, V>
where
    V::Tag: Ord,
{
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Ord + Clone, V: HasTag> BiMap<K, V>
where
    V::Tag: Ord,
{
    /// The empty bimap.
    pub fn new() -> Self {
        BiMap {
            there: BTreeMap::new(),
            back: BTreeMap::new(),
        }
    }

    /// Is this bimap empty?
    pub fn is_empty(&self) -> bool {
        self.there.is_empty()
    }

    /// The number of key/value pairs.
    pub fn len(&self) -> usize {
        self.there.len()
    }

    /// Is `k` a key of this map? `O(log n)`.
    pub fn source(&self, k: &K) -> bool {
        self.there.contains_key(k)
    }

    /// Is `t` the tag of some value in this map? `O(log n)`.
    pub fn target(&self, t: &V::Tag) -> bool {
        self.back.contains_key(t)
    }

    /// Look up by key. `O(log n)`.
    pub fn lookup(&self, k: &K) -> Option<&V> {
        self.there.get(k)
    }

    /// Look up by tag. `O(log n)`.
    pub fn inv_lookup(&self, t: &V::Tag) -> Option<&K> {
        self.back.get(t)
    }

    /// The singleton map `{k -> v}`. `O(1)`.
    pub fn singleton(k: K, v: V) -> Self {
        let mut m = Self::new();
        m.insert(k, v);
        m
    }

    /// Insert `v` at `k`, overwriting any existing binding. `O(log n)`.
    ///
    /// # Precondition
    /// If `v` has a tag, no key other than `k` may already map to a value
    /// with the same tag (otherwise the removed key's `there` entry becomes
    /// stale relative to `back`, breaking [`BiMap::invariant`] — exactly as
    /// upstream, uncaught).
    pub fn insert(&mut self, k: K, v: V) {
        if let Some(old_tag) = self.there.get(&k).and_then(V::tag) {
            self.back.remove(&old_tag);
        }
        if let Some(new_tag) = v.tag() {
            self.back.insert(new_tag, k.clone());
        }
        self.there.insert(k, v);
    }

    /// Modify (or insert, or remove) the value at `k`, applying `f` to the
    /// current value if any. `O(log n)`.
    ///
    /// # Precondition
    /// If the value `f` produces has a tag, no key other than `k` may already
    /// map to a value with that tag.
    pub fn alter(&mut self, k: K, f: impl FnOnce(Option<V>) -> Option<V>) {
        let old = self.there.remove(&k);
        let old_tag = old.as_ref().and_then(V::tag);
        match f(old) {
            None => {
                if let Some(t) = old_tag {
                    self.back.remove(&t);
                }
            }
            Some(v) => {
                let new_tag = v.tag();
                // Upstream special-cases an unchanged tag to avoid touching
                // `back` at all; we mirror that rather than unconditionally
                // remove-then-reinsert (contrast with `insert`, above, which
                // upstream itself does not bother to special-case either).
                if old_tag != new_tag {
                    if let Some(t) = old_tag {
                        self.back.remove(&t);
                    }
                    if let Some(t) = new_tag {
                        self.back.insert(t, k.clone());
                    }
                }
                self.there.insert(k, v);
            }
        }
    }

    /// Modify the value at `k` if present; removing it if `f` returns
    /// `None`. `O(log n)`.
    ///
    /// # Precondition
    /// Same as [`BiMap::alter`].
    pub fn update(&mut self, k: K, f: impl FnOnce(V) -> Option<V>) {
        self.alter(k, |old| old.and_then(f));
    }

    /// Modify the value at `k` if present. `O(log n)`.
    ///
    /// # Precondition
    /// Same as [`BiMap::alter`].
    pub fn adjust(&mut self, k: K, f: impl FnOnce(V) -> V) {
        self.update(k, |v| Some(f(v)));
    }

    /// Insert `v` at `k`, combining with any existing value via `f(k, v,
    /// old)`. Returns the old value, if there was one. `O(log n)`.
    ///
    /// # Precondition
    /// Same as [`BiMap::alter`], applied to the value that ends up inserted.
    pub fn insert_lookup_with_key(
        &mut self,
        k: K,
        v: V,
        f: impl FnOnce(&K, &V, &V) -> V,
    ) -> Option<V> {
        let mut old_out: Option<V> = None;
        let k_for_f = k.clone();
        self.alter(k, |old| match old {
            None => Some(v),
            Some(old_v) => {
                let combined = f(&k_for_f, &v, &old_v);
                old_out = Some(old_v);
                Some(combined)
            }
        });
        old_out
    }

    /// Apply `f` to every value, given access to its key. `O(n log n)`.
    ///
    /// Consumes `self`: see the module-level deviation note.
    ///
    /// # Precondition
    /// `tag` must be injective on `{ f(k, v) | (k, v) in self }`, and for any
    /// two distinct bindings whose images under `f` both have a defined tag,
    /// those images' tags must differ.
    pub fn map_with_key(self, f: impl Fn(&K, &V) -> V) -> Self {
        let mut out = Self::new();
        for (k, v) in self.there {
            let new_v = f(&k, &v);
            out.insert(k, new_v);
        }
        out
    }

    /// Apply `f` to every value, given access to its key, without touching
    /// the back-map. `O(n)`.
    ///
    /// Consumes `self`: see the module-level deviation note.
    ///
    /// # Precondition
    /// `f(k, v)` must have exactly the same tag as `v`, for every binding `k
    /// -> v`.
    pub fn map_with_key_fixed_tags(mut self, f: impl Fn(&K, &V) -> V) -> Self {
        self.there = self
            .there
            .into_iter()
            .map(|(k, v)| {
                let new_v = f(&k, &v);
                (k, new_v)
            })
            .collect();
        self
    }

    /// Left-biased union: on a colliding key, `self`'s binding wins.
    ///
    /// # Precondition
    /// See upstream's `unionPrecondition`: informally, the two maps must not
    /// disagree about which key owns a given tag.
    pub fn union(mut self, other: Self) -> Self {
        for (k, v) in other.there {
            self.there.entry(k).or_insert(v);
        }
        for (t, k) in other.back {
            self.back.entry(t).or_insert(k);
        }
        self
    }

    /// Build a bimap from a list of key/value pairs.
    ///
    /// Matches upstream's actual (`foldr`-based) tie-breaking: **the first**
    /// entry for a repeated key wins, not the last — see the module-level
    /// deviation note.
    ///
    /// # Precondition
    /// `tag` must be injective on the values in `entries`, and no two pairs
    /// with different keys may carry values with the same defined tag.
    pub fn from_list(entries: impl IntoIterator<Item = (K, V)>) -> Self {
        let mut m = Self::new();
        for (k, v) in entries {
            if !m.source(&k) {
                m.insert(k, v);
            }
        }
        m
    }

    /// The keys, in ascending order. `O(n)`.
    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.there.keys()
    }

    /// The values, ordered by their corresponding keys. `O(n)`.
    pub fn elems(&self) -> impl Iterator<Item = &V> {
        self.there.values()
    }

    /// The key/value pairs, in ascending order of key. `O(n)`.
    pub fn to_list(&self) -> impl Iterator<Item = (&K, &V)> {
        self.there.iter()
    }

    /// Build directly from two lists that are already sorted and hold
    /// distinct keys/tags respectively — the precondition is **not**
    /// checked.
    ///
    /// # Precondition
    /// See upstream's `fromDistinctAscendingListsPrecondition`: both lists
    /// must be sorted and duplicate-free, and the second list must be
    /// exactly the tag-image of the first (in the same order).
    pub fn from_distinct_ascending_lists(there: Vec<(K, V)>, back: Vec<(V::Tag, K)>) -> Self {
        BiMap {
            there: there.into_iter().collect(),
            back: back.into_iter().collect(),
        }
    }

    /// The two lists [`BiMap::from_distinct_ascending_lists`] expects. `O(n)`.
    #[allow(clippy::type_complexity)]
    pub fn to_distinct_ascending_lists(&self) -> (Vec<(&K, &V)>, Vec<(&V::Tag, &K)>) {
        (self.there.iter().collect(), self.back.iter().collect())
    }

    /// Check the bimap invariant: the back-map is exactly the tag-image of
    /// the forward map, and `tag` is injective on the stored values.
    ///
    /// `O(n log n)` for the back-map comparison, `O(n^2)` for the injectivity
    /// check (matching upstream's list-comprehension `tagInjectiveFor`) — use
    /// in tests and `debug_assert!`s, not on a hot path.
    pub fn invariant(&self) -> bool
    where
        K: Eq,
        V: PartialEq,
    {
        let expected: BTreeMap<V::Tag, K> = self
            .there
            .iter()
            .filter_map(|(k, v)| v.tag().map(|t| (t, k.clone())))
            .collect();
        expected == self.back && tag_injective_for(self.there.values())
    }
}

/// Is `tag` injective on the values yielded by `vs`? `O(n^2)`.
///
/// Mirrors upstream's `tagInjectiveFor`: only values that actually have a tag
/// are constrained.
pub fn tag_injective_for<'a, V>(vs: impl Iterator<Item = &'a V> + Clone) -> bool
where
    V: HasTag + PartialEq + 'a,
    V::Tag: PartialEq,
{
    vs.clone().all(|v1| {
        let t1 = v1.tag();
        vs.clone().all(|v2| {
            if t1.is_some() && t1 == v2.tag() {
                v1 == v2
            } else {
                true
            }
        })
    })
}

impl<K: Ord + PartialEq, V: HasTag + PartialEq> PartialEq for BiMap<K, V>
where
    V::Tag: Ord,
{
    /// Matches upstream: equality (and, below, ordering) is defined on the
    /// forward map alone. Two bimaps satisfying [`BiMap::invariant`] and
    /// having equal forward maps necessarily have equal back-maps too, so
    /// this loses no information for well-formed values.
    fn eq(&self, other: &Self) -> bool {
        self.there == other.there
    }
}

impl<K: Ord + Eq, V: HasTag + Eq> Eq for BiMap<K, V> where V::Tag: Ord {}

impl<K: Ord, V: HasTag + Ord> PartialOrd for BiMap<K, V>
where
    V::Tag: Ord,
{
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<K: Ord, V: HasTag + Ord> Ord for BiMap<K, V>
where
    V::Tag: Ord,
{
    fn cmp(&self, other: &Self) -> Ordering {
        self.there.cmp(&other.there)
    }
}

/// A convenience [`HasTag`] instance for values with no reverse-lookup key at
/// all: `()`'s tag is always absent, so a `BiMap<K, V>` used purely as an
/// ordinary map (never populating `back`) still satisfies
/// [`BiMap::invariant`] trivially. Not present upstream (Haskell picks the
/// `HasTag` instance from `V` alone, never needs a placeholder); added
/// because Rust has no way to leave `Tag` unconstrained when a caller does
/// not need reverse lookup.
impl HasTag for () {
    type Tag = ();
    fn tag(&self) -> Option<()> {
        None
    }
}

/// Panic helper mirroring upstream code that treats a broken invariant as
/// `__IMPOSSIBLE__` rather than a recoverable error.
pub fn assert_invariant<K, V>(m: &BiMap<K, V>)
where
    K: Ord + Clone + Eq,
    V: HasTag + PartialEq,
    V::Tag: Ord,
{
    if !m.invariant() {
        impossible!();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tiny tagged value: even numbers are tagged by half their value,
    /// odd numbers are untagged.
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct EvenHalved(i64);

    impl HasTag for EvenHalved {
        type Tag = i64;
        fn tag(&self) -> Option<i64> {
            (self.0 % 2 == 0).then_some(self.0 / 2)
        }
    }

    /// A value tagged by `self.0 % 3`: unlike `EvenHalved` (whose tag is
    /// injective on *all* values, since `n/2` recovers `n` for even `n`),
    /// this genuinely collapses distinct values onto the same tag, so it can
    /// exhibit a real tag-injectivity violation in tests below.
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Bucketed(i64);

    impl HasTag for Bucketed {
        type Tag = i64;
        fn tag(&self) -> Option<i64> {
            Some(self.0 % 3)
        }
    }

    #[test]
    fn empty_map_is_empty_and_satisfies_the_invariant() {
        let m: BiMap<&str, EvenHalved> = BiMap::new();
        assert!(m.is_empty());
        assert_eq!(m.len(), 0);
        assert!(m.invariant());
    }

    #[test]
    fn insert_maintains_forward_and_back_lookup() {
        let mut m = BiMap::new();
        m.insert("a", EvenHalved(4));
        assert_eq!(m.lookup(&"a"), Some(&EvenHalved(4)));
        assert_eq!(m.inv_lookup(&2), Some(&"a"));
        assert!(m.source(&"a"));
        assert!(m.target(&2));
        assert!(m.invariant());
    }

    #[test]
    fn insert_untagged_value_only_touches_the_forward_map() {
        let mut m = BiMap::new();
        m.insert("a", EvenHalved(3)); // odd => no tag
        assert_eq!(m.lookup(&"a"), Some(&EvenHalved(3)));
        assert!(!m.target(&1));
        assert!(m.invariant());
    }

    #[test]
    fn reinserting_at_the_same_key_retags_correctly() {
        let mut m = BiMap::new();
        m.insert("a", EvenHalved(4)); // tag 2
        m.insert("a", EvenHalved(6)); // tag 3, should drop tag 2's back-entry
        assert_eq!(m.inv_lookup(&2), None);
        assert_eq!(m.inv_lookup(&3), Some(&"a"));
        assert!(m.invariant());
    }

    #[test]
    fn alter_can_insert_update_and_delete() {
        let mut m: BiMap<&str, EvenHalved> = BiMap::new();
        m.alter("a", |old| {
            assert_eq!(old, None);
            Some(EvenHalved(8))
        });
        assert_eq!(m.lookup(&"a"), Some(&EvenHalved(8)));
        assert_eq!(m.inv_lookup(&4), Some(&"a"));

        m.alter("a", |old| {
            assert_eq!(old, Some(EvenHalved(8)));
            Some(EvenHalved(10))
        });
        assert_eq!(m.inv_lookup(&4), None);
        assert_eq!(m.inv_lookup(&5), Some(&"a"));

        m.alter("a", |_| None);
        assert_eq!(m.lookup(&"a"), None);
        assert_eq!(m.inv_lookup(&5), None);
        assert!(m.invariant());
    }

    #[test]
    fn update_and_adjust() {
        let mut m = BiMap::new();
        m.insert("a", EvenHalved(2));
        m.adjust("a", |EvenHalved(n)| EvenHalved(n + 2));
        assert_eq!(m.lookup(&"a"), Some(&EvenHalved(4)));

        m.update("a", |_| None);
        assert_eq!(m.lookup(&"a"), None);
        assert!(m.invariant());
    }

    #[test]
    fn insert_lookup_with_key_returns_the_old_value() {
        let mut m = BiMap::new();
        assert_eq!(
            m.insert_lookup_with_key("a", EvenHalved(2), |_, new, _old| new.clone()),
            None
        );
        let old = m.insert_lookup_with_key("a", EvenHalved(4), |_, new, old| {
            EvenHalved(new.0 + old.0)
        });
        assert_eq!(old, Some(EvenHalved(2)));
        assert_eq!(m.lookup(&"a"), Some(&EvenHalved(6)));
        assert!(m.invariant());
    }

    #[test]
    fn union_is_left_biased() {
        // The `union` precondition (see its doc comment) requires that a key
        // present in both maps not disagree on tag; give both sides the same
        // "a" binding so the merge is invariant-preserving, and check that
        // it's `left`'s copy (rather than, say, an arbitrary one) that
        // survives.
        let mut left = BiMap::new();
        left.insert("a", EvenHalved(2));
        let mut right = BiMap::new();
        right.insert("a", EvenHalved(2));
        right.insert("b", EvenHalved(6));

        let merged = left.union(right);
        assert_eq!(merged.lookup(&"a"), Some(&EvenHalved(2)));
        assert_eq!(merged.lookup(&"b"), Some(&EvenHalved(6)));
        assert!(merged.invariant());
    }

    #[test]
    fn from_list_lets_the_first_entry_for_a_key_win() {
        // See the module-level deviation note: this matches upstream's
        // actual `foldr`-based implementation, not its haddock comment.
        let m = BiMap::from_list([
            ("a", EvenHalved(2)),
            ("a", EvenHalved(4)),
            ("b", EvenHalved(6)),
        ]);
        assert_eq!(m.lookup(&"a"), Some(&EvenHalved(2)));
        assert_eq!(m.lookup(&"b"), Some(&EvenHalved(6)));
        assert!(m.invariant());
    }

    #[test]
    fn map_with_key_rebuilds_the_back_map() {
        let mut m = BiMap::new();
        m.insert("a", EvenHalved(2));
        m.insert("b", EvenHalved(4));
        let doubled = m.map_with_key(|_k, EvenHalved(n)| EvenHalved(n * 2));
        assert_eq!(doubled.lookup(&"a"), Some(&EvenHalved(4)));
        assert_eq!(doubled.inv_lookup(&2), Some(&"a"));
        assert_eq!(doubled.inv_lookup(&1), None); // stale tag from before the map
        assert!(doubled.invariant());
    }

    #[test]
    fn map_with_key_fixed_tags_leaves_back_map_untouched() {
        let mut m = BiMap::new();
        m.insert("a", EvenHalved(2));
        // Same tag before and after (2 -> 1, still 1): satisfies the
        // precondition, back map is reused verbatim.
        let renamed = m.clone().map_with_key_fixed_tags(|_k, v| v.clone());
        assert_eq!(renamed.inv_lookup(&1), Some(&"a"));
        assert!(renamed.invariant());
    }

    #[test]
    fn to_list_keys_and_elems_are_key_ordered() {
        let mut m = BiMap::new();
        m.insert("b", EvenHalved(4));
        m.insert("a", EvenHalved(2));
        assert_eq!(m.keys().collect::<Vec<_>>(), vec![&"a", &"b"]);
        assert_eq!(
            m.elems().collect::<Vec<_>>(),
            vec![&EvenHalved(2), &EvenHalved(4)]
        );
        assert_eq!(
            m.to_list().collect::<Vec<_>>(),
            vec![(&"a", &EvenHalved(2)), (&"b", &EvenHalved(4))]
        );
    }

    #[test]
    fn distinct_ascending_lists_round_trip() {
        let mut m = BiMap::new();
        m.insert("a", EvenHalved(2));
        m.insert("b", EvenHalved(4));
        let (there, back) = m.to_distinct_ascending_lists();
        let there: Vec<(&str, EvenHalved)> = there.into_iter().map(|(k, v)| (*k, v.clone())).collect();
        let back: Vec<(i64, &str)> = back.into_iter().map(|(t, k)| (*t, *k)).collect();
        let rebuilt = BiMap::from_distinct_ascending_lists(there, back);
        assert_eq!(rebuilt, m);
        assert!(rebuilt.invariant());
    }

    #[test]
    fn eq_and_ord_only_look_at_the_forward_map() {
        let mut a = BiMap::new();
        a.insert("x", EvenHalved(2));
        let mut b = BiMap::new();
        b.insert("x", EvenHalved(2));
        assert_eq!(a, b);
        assert_eq!(a.cmp(&b), Ordering::Equal);
    }

    #[test]
    fn violating_the_tag_precondition_is_detectable_via_invariant() {
        // Two different keys with two *distinct* values that happen to share
        // a tag: `insert` does not stop this (matching upstream), but
        // `invariant()` catches it, since `tag` is not injective on
        // `{Bucketed(1), Bucketed(4)}` (both tag to 1).
        let mut m = BiMap::new();
        m.insert("a", Bucketed(1)); // tag 1
        m.insert("b", Bucketed(4)); // tag 1 again, different key *and* value
        assert!(!m.invariant());
    }

    #[test]
    #[should_panic]
    fn assert_invariant_panics_on_a_broken_bimap() {
        let mut m = BiMap::new();
        m.insert("a", Bucketed(1));
        m.insert("b", Bucketed(4));
        assert_invariant(&m);
    }
}
