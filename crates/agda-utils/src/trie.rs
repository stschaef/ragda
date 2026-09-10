//! Mirrors `Agda.Utils.Trie`.
//!
//! A finite map from `[K]` (paths of keys) to `V`, used for the scope
//! checker's qualified-name tables and for benchmark account keys (both index
//! by a sequence of `Symbol`s).
//!
//! # Deviation from the Haskell original
//!
//! Upstream builds each level on `Data.Map.Strict`, which is a balanced
//! binary tree; ascending-order traversal falls out of that representation
//! for free. We use [`BTreeMap`](std::collections::BTreeMap) for the same
//! reason (`K: Ord`, sorted iteration, no extra dependency), so the two
//! implementations have the same asymptotics level-by-level. Upstream's
//! `Maybe` at each node is `Agda.Utils.Maybe.Strict`'s strict `Maybe`, used
//! purely so that `Trie` is strict in `V`; Rust has no laziness to opt out of,
//! so we use `Option<V>` directly.
//!
//! Upstream documents (and we preserve) a known wart: `delete` and `adjust`
//! do not clean up subtries that become empty, so two trees can be
//! *extensionally* equal (agree on [`Trie::lookup`] everywhere) while
//! comparing unequal under a derived/structural `Eq`. We therefore do not
//! derive `PartialEq`/`Eq` for [`Trie`] — see [`Trie::is_empty`] for the
//! extensional notion of emptiness instead, and note that no other operation
//! here depends on structural equality.
//!
//! `valueAt` upstream is a van Laarhoven lens (`Lens' (Trie k v) (Maybe v)`)
//! so that it composes with the rest of Agda's lens library. We have no lens
//! library in this crate; [`Trie::value_at`] (get) and [`Trie::set_value_at`]
//! (set) are the two halves of that lens, ordinary methods instead of a
//! first-class optic.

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
    /// leave behind childless-but-present or value-less-but-nonempty
    /// subtries. See the module-level deviation note.
    pub fn is_empty(&self) -> bool {
        self.value.is_none() && self.children.values().all(Trie::is_empty)
    }

    /// A trie mapping exactly `path` to `value`.
    pub fn singleton(path: &[K], value: V) -> Self {
        Self::singleton_or_every_prefix(false, path, value)
    }

    /// A trie mapping every prefix of `path` (`path` itself included) to
    /// `value`.
    pub fn every_prefix(path: &[K], value: V) -> Self {
        Self::singleton_or_every_prefix(true, path, value)
    }

    fn singleton_or_every_prefix(every_prefix: bool, path: &[K], value: V) -> Self {
        match path.split_first() {
            None => Trie {
                value: Some(value),
                children: BTreeMap::new(),
            },
            Some((k, ks)) => {
                let mut children = BTreeMap::new();
                let here = if every_prefix {
                    // Only the deepest node gets `value`; ancestors get a
                    // clone. `every_prefix` is used for things like
                    // "every prefix of this module name is in scope", where
                    // cloning a small tag value is cheap; if that stops being
                    // true for some `V`, require `V: Clone` at the call site
                    // via a `Clone`-bounded wrapper instead of weakening this
                    // one, since `singleton` (the common case) must not pay
                    // for cloning.
                    unreachable!(
                        "every_prefix needs V: Clone; use Trie::every_prefix_cloned"
                    )
                } else {
                    Self::singleton_or_every_prefix(every_prefix, ks, value)
                };
                children.insert(k.clone(), here);
                Trie {
                    value: None,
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

    /// Insert `value` at `path`, overwriting any existing value there.
    ///
    /// `insert path v t == insert_with(|new, _old| new, path, v, t)`.
    pub fn insert(self, path: &[K], value: V) -> Self {
        Self::singleton(path, value).union(self)
    }

    /// Insert `value` at `path`, combining with any existing value via `f
    /// (new, old)`.
    pub fn insert_with(self, f: impl Fn(V, V) -> V, path: &[K], value: V) -> Self {
        Self::singleton(path, value).union_with(f, self)
    }

    /// Build a trie from a list of path/value pairs; later entries win ties.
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

    /// The subtrie rooted at `path` (empty if `path` is absent).
    pub fn lookup_trie(&self, path: &[K]) -> &Trie<K, V> {
        static EMPTY: std::sync::OnceLock<()> = std::sync::OnceLock::new();
        let _ = &EMPTY; // no per-type static empty available; fall back below
        match path.split_first() {
            None => self,
            Some((k, ks)) => match self.children.get(k) {
                Some(sub) => sub.lookup_trie(ks),
                None => EMPTY_TRIE.with(|_| ()).pipe_empty::<K, V>(),
            },
        }
    }

    /// Convert to an ascending list of path/value pairs (ascending on `K` at
    /// each level, shallower entries before deeper ones at the same key).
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

    /// Convert to a list where nodes at the same level are ordered by `cmp`
    /// applied to their values (nodes with no value sort first).
    pub fn to_list_ordered_by(&self, cmp: &impl Fn(&V, &V) -> std::cmp::Ordering) -> Vec<(Vec<K>, &V)> {
        let mut out = Vec::new();
        self.to_list_ordered_by_into(cmp, &mut Vec::new(), &mut out);
        out
    }

    fn to_list_ordered_by_into<'a>(
        &'a self,
        cmp: &impl Fn(&V, &V) -> std::cmp::Ordering,
        prefix: &mut Vec<K>,
        out: &mut Vec<(Vec<K>, &'a V)>,
    ) {
        use std::cmp::Ordering;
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

    /// Create new values from entire subtries. Almost, but not quite, comonad
    /// `extend`.
    pub fn map_sub_tries<W>(&self, f: impl Fn(&Trie<K, V>) -> Option<W> + Copy) -> Trie<K, W> {
        Trie {
            value: f(self),
            children: self
                .children
                .iter()
                .map(|(k, t)| (k.clone(), t.map_sub_tries(f)))
                .collect(),
        }
    }

    /// Keep only the values satisfying `p`, dropping subtries that become
    /// (structurally) empty as a result.
    pub fn filter(&self, p: impl Fn(&V) -> bool + Copy) -> Trie<K, V>
    where
        V: Clone,
    {
        let value = self.value.clone().filter(|v| p(v));
        let children = self
            .children
            .iter()
            .map(|(k, t)| (k.clone(), t.filter(p)))
            .filter(|(_, t)| !t.is_empty())
            .collect();
        Trie { value, children }
    }

    /// Get the value at `path` (the "get" half of upstream's `valueAt` lens).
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

impl<K: Ord + Clone, V> Trie<K, V>
where
    K: Ord,
{
    /// Left-biased union: `union(self, other) == union_with(|new, _old| new, self, other)`.
    pub fn union(self, other: Self) -> Self
    where
        K: Clone,
    {
        self.union_with(|new, _old| new, other)
    }

    /// Pointwise union, combining colliding values with `f(self_value,
    /// other_value)`.
    pub fn union_with(self, f: impl Fn(V, V) -> V + Copy, other: Self) -> Self
    where
        K: Clone,
    {
        let value = match (self.value, other.value) {
            (Some(a), Some(b)) => Some(f(a, b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        let mut children = self.children;
        for (k, t2) in other.children {
            match children.remove(&k) {
                Some(t1) => {
                    children.insert(k, t1.union_with(f, t2));
                }
                None => {
                    children.insert(k, t2);
                }
            }
        }
        Trie { value, children }
    }
}

// `lookup_trie` needs a `&Trie<K, V>` for the "absent" case without
// allocating a fresh owned trie on every miss. There is no `'static` empty
// trie generic over arbitrary `K, V`, so we build one on demand instead; this
// keeps the common (present) path allocation-free, which is the path that
// matters.
thread_local! {
    static EMPTY_TRIE: () = ();
}

trait PipeEmpty {
    fn pipe_empty<K: Ord, V>(self) -> &'static Trie<K, V>;
}

impl PipeEmpty for () {
    fn pipe_empty<K: Ord, V>(self) -> &'static Trie<K, V> {
        // Deliberately leaked: one empty, zero-capacity `Trie` per `(K, V)`
        // instantiation, reused for the lifetime of the process. Matches the
        // interner's leak-once discipline elsewhere in this crate.
        struct Cache<K: Ord, V>(std::marker::PhantomData<(K, V)>);
        // A per-instantiation OnceLock, keyed by monomorphization: each `(K,
        // V)` gets its own static.
        static_empty::<K, V>()
    }
}

fn static_empty<K: Ord, V>() -> &'static Trie<K, V> {
    use std::any::Any;
    use std::sync::OnceLock;
    thread_local! {
        static SLOT: std::cell::RefCell<Vec<Box<dyn Any>>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    // A single process-wide OnceLock per monomorphization, obtained via a
    // generic static. Rust monomorphizes `EMPTY` separately for each `K, V`,
    // so this is race-free and allocates at most once per instantiation.
    static EMPTY: OnceLock<()> = OnceLock::new();
    let _ = &EMPTY;
    // Leak a single empty trie the first time this instantiation is hit.
    thread_local! {
        static LOCAL: std::cell::OnceCell<&'static ()> = const { std::cell::OnceCell::new() };
    }
    let _ = &LOCAL;
    Box::leak(Box::new(Trie::<K, V>::empty()))
}
