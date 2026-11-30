//! Persistent ordered maps and sets that cost what they hold.
//!
//! # Why not `im::OrdMap` everywhere
//!
//! `im::OrdMap` is a B-tree whose every node is a fixed array of 64 key
//! slots and 65 child pointers (`im` 15's `OrdChunkSize`), and every map has
//! a root node even when it is empty.  A scope is a dozen such maps (three
//! name spaces of names, name parts, modules and the in-scope set, plus the
//! imports) and each name part one more, most of them empty or holding a
//! handful of entries.  Measured on 1lab's `Cat.Total`, whose 277 imports
//! all come from interfaces: about 0.5 GB of the 1.2 GB the imported scopes
//! took was those mostly-empty nodes.
//!
//! Upstream's `Data.Map` is a size-balanced tree with one small node per
//! entry and a shared `Tip` for the empty map, so an upstream scope costs
//! what it holds.  [`PMap`] gets the same property without giving up the
//! persistent B-tree for the maps that are large: a map of at most
//! [`SMALL_MAX`] entries is a sorted vector behind an `Rc` (no allocation at
//! all when empty), copied on write, and a larger one is an `im::OrdMap`.
//! The representation is not observable: iteration is in key order either
//! way, equality and hashing are by content, and `Debug` prints what
//! `im::OrdMap`'s does.

use im::{OrdMap, OrdSet};
use std::borrow::Borrow;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

/// The most entries a map keeps in its vector form.
pub const SMALL_MAX: usize = 16;

/// A persistent map ordered by key.  See the module documentation.
pub struct PMap<K, V>(Repr<K, V>);

enum Repr<K, V> {
    /// At most [`SMALL_MAX`] entries, sorted by key, keys distinct.  `None`
    /// is the empty map.
    Small(Option<Rc<Vec<(K, V)>>>),
    /// More than [`SMALL_MAX`] entries (a map that shrinks stays here).
    Large(OrdMap<K, V>),
}

impl<K, V> Clone for PMap<K, V> {
    fn clone(&self) -> Self {
        PMap(match &self.0 {
            Repr::Small(v) => Repr::Small(v.clone()),
            Repr::Large(m) => Repr::Large(m.clone()),
        })
    }
}

impl<K, V> Default for PMap<K, V> {
    fn default() -> Self {
        PMap(Repr::Small(None))
    }
}

impl<K: Ord + Clone, V: Clone> PMap<K, V> {
    /// The empty map.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The map with one entry.
    #[must_use]
    pub fn unit(k: K, v: V) -> Self {
        PMap(Repr::Small(Some(Rc::new(vec![(k, v)]))))
    }

    #[must_use]
    pub fn len(&self) -> usize {
        match &self.0 {
            Repr::Small(None) => 0,
            Repr::Small(Some(v)) => v.len(),
            Repr::Large(m) => m.len(),
        }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn small_find<BK>(v: &[(K, V)], k: &BK) -> Result<usize, usize>
    where
        BK: Ord + ?Sized,
        K: Borrow<BK>,
    {
        v.binary_search_by(|(x, _)| x.borrow().cmp(k))
    }

    #[must_use]
    pub fn get<BK>(&self, k: &BK) -> Option<&V>
    where
        BK: Ord + ?Sized,
        K: Borrow<BK>,
    {
        match &self.0 {
            Repr::Small(None) => None,
            Repr::Small(Some(v)) => Self::small_find(v, k).ok().map(|i| &v[i].1),
            Repr::Large(m) => m.get(k),
        }
    }

    #[must_use]
    pub fn get_key_value<BK>(&self, k: &BK) -> Option<(&K, &V)>
    where
        BK: Ord + ?Sized,
        K: Borrow<BK>,
    {
        match &self.0 {
            Repr::Small(None) => None,
            Repr::Small(Some(v)) => Self::small_find(v, k).ok().map(|i| (&v[i].0, &v[i].1)),
            Repr::Large(m) => m.get_key_value(k),
        }
    }

    #[must_use]
    pub fn contains_key<BK>(&self, k: &BK) -> bool
    where
        BK: Ord + ?Sized,
        K: Borrow<BK>,
    {
        self.get(k).is_some()
    }

    /// A mutable reference to the value at `k`, copying shared structure on
    /// the way, as `im::OrdMap::get_mut`.
    pub fn get_mut<BK>(&mut self, k: &BK) -> Option<&mut V>
    where
        BK: Ord + ?Sized,
        K: Borrow<BK>,
    {
        match &mut self.0 {
            Repr::Small(None) => None,
            Repr::Small(Some(v)) => {
                let i = Self::small_find(v, k).ok()?;
                Some(&mut Rc::make_mut(v)[i].1)
            }
            Repr::Large(m) => m.get_mut(k),
        }
    }

    /// Insert, returning the previous value at the key.  As in `im`, the
    /// entry is replaced whole: an equal key that differs (a range, a
    /// spelling) is the new one.
    pub fn insert(&mut self, k: K, val: V) -> Option<V> {
        match &mut self.0 {
            Repr::Small(slot) => {
                let v = slot.get_or_insert_with(|| Rc::new(Vec::new()));
                match Self::small_find(v, &k) {
                    Ok(i) => Some(std::mem::replace(&mut Rc::make_mut(v)[i], (k, val)).1),
                    Err(i) if v.len() < SMALL_MAX => {
                        Rc::make_mut(v).insert(i, (k, val));
                        None
                    }
                    Err(_) => {
                        let mut m: OrdMap<K, V> = v.iter().cloned().collect();
                        m.insert(k, val);
                        self.0 = Repr::Large(m);
                        None
                    }
                }
            }
            Repr::Large(m) => m.insert(k, val),
        }
    }

    /// Remove, returning the value that was at the key.
    pub fn remove<BK>(&mut self, k: &BK) -> Option<V>
    where
        BK: Ord + ?Sized,
        K: Borrow<BK>,
    {
        match &mut self.0 {
            Repr::Small(None) => None,
            Repr::Small(slot @ Some(_)) => {
                let v = slot.as_mut()?;
                let i = Self::small_find(v, k).ok()?;
                let (_, x) = Rc::make_mut(v).remove(i);
                if v.is_empty() {
                    *slot = None;
                }
                Some(x)
            }
            Repr::Large(m) => m.remove(k),
        }
    }

    /// A copy with `k` set to `v`.
    #[must_use]
    pub fn update(&self, k: K, v: V) -> Self {
        let mut out = self.clone();
        out.insert(k, v);
        out
    }

    /// A copy without `k`.
    #[must_use]
    pub fn without<BK>(&self, k: &BK) -> Self
    where
        BK: Ord + ?Sized,
        K: Borrow<BK>,
    {
        let mut out = self.clone();
        out.remove(k);
        out
    }

    /// `Data.Map.alter`: a copy with the entry at `k` replaced by `f` of it.
    #[must_use]
    pub fn alter<F>(&self, f: F, k: K) -> Self
    where
        F: FnOnce(Option<V>) -> Option<V>,
    {
        let mut out = self.clone();
        let old = out.remove(&k);
        if let Some(v) = f(old) {
            out.insert(k, v);
        }
        out
    }

    /// `im::OrdMap::union_with`, step for step: `f(ours, theirs)` on a key
    /// both maps hold, and the smaller map is consumed into the larger, so a
    /// surviving key is the smaller map's.
    #[must_use]
    pub fn union_with<F>(self, other: Self, mut f: F) -> Self
    where
        F: FnMut(V, V) -> V,
    {
        if let (Repr::Large(a), Repr::Large(b)) = (&self.0, &other.0) {
            return PMap(Repr::Large(a.clone().union_with(b.clone(), f)));
        }
        let (mut out, consumed, flip) = if self.len() >= other.len() {
            (self, other, false)
        } else {
            (other, self, true)
        };
        for (k, v) in consumed {
            let merged = match out.remove(&k) {
                Some(kept) if flip => f(v, kept),
                Some(kept) => f(kept, v),
                None => v,
            };
            out.insert(k, merged);
        }
        out
    }

    /// `Data.Map.unionWith f`: `f(ours, theirs)` on a key both maps hold,
    /// and on such a key **ours** survives, whichever map is the larger
    /// (`Data.Map.Internal.unionWith` links the left map's `k1`).
    ///
    /// [`Self::union_with`] keeps the smaller map's key instead, as
    /// `im::OrdMap::union_with` does.  Keys that compare equal can still
    /// differ (a concrete name's range), so under that rule merging the
    /// same map in again could change the result, and whether it did
    /// depended on the sizes; under this one `union_with_left(union_with_left(a,
    /// b), b) = union_with_left(a, b)` whenever `f` is idempotent in its second
    /// argument.
    #[must_use]
    pub fn union_with_left<F>(self, other: Self, mut f: F) -> Self
    where
        F: FnMut(V, V) -> V,
    {
        if self.len() >= other.len() {
            let mut out = self;
            for (k, theirs) in other {
                let ours_key = out.get_key_value(&k).map(|(ok, _)| ok.clone());
                match ours_key {
                    Some(ok) => {
                        let ours = out.remove(&k).expect("the key was just found");
                        out.insert(ok, f(ours, theirs));
                    }
                    None => {
                        out.insert(k, theirs);
                    }
                }
            }
            out
        } else {
            let mut out = other;
            for (k, ours) in self {
                let merged = match out.remove(&k) {
                    Some(theirs) => f(ours, theirs),
                    None => ours,
                };
                // Their key went with `remove`: ours is the one inserted.
                out.insert(k, merged);
            }
            out
        }
    }

    /// `im::OrdMap::union`, step for step: the smaller map's entries are
    /// added to the larger where its key is absent (so on a key both hold,
    /// the **larger** map's entry is kept, whichever side it is).
    #[must_use]
    pub fn union(self, other: Self) -> Self {
        let (mut out, consumed) = if self.len() >= other.len() { (self, other) } else { (other, self) };
        for (k, v) in consumed {
            if !out.contains_key(&k) {
                out.insert(k, v);
            }
        }
        out
    }

    /// Do the two maps share their representation?  `true` only if they are
    /// equal (two empty maps are).
    #[must_use]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Repr::Small(None), Repr::Small(None)) => true,
            (Repr::Small(Some(a)), Repr::Small(Some(b))) => Rc::ptr_eq(a, b),
            (Repr::Large(a), Repr::Large(b)) => a.ptr_eq(b),
            _ => false,
        }
    }

    /// The entries in key order.
    #[must_use]
    pub fn iter(&self) -> Iter<'_, K, V> {
        Iter(match &self.0 {
            Repr::Small(None) => IterRepr::Small([].iter()),
            Repr::Small(Some(v)) => IterRepr::Small(v.iter()),
            Repr::Large(m) => IterRepr::Large(m.iter()),
        })
    }

    pub fn keys(&self) -> impl DoubleEndedIterator<Item = &K> + '_ {
        self.iter().map(|(k, _)| k)
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = &V> + '_ {
        self.iter().map(|(_, v)| v)
    }

    /// The least entry.
    #[must_use]
    pub fn get_min(&self) -> Option<&(K, V)> {
        match &self.0 {
            Repr::Small(None) => None,
            Repr::Small(Some(v)) => v.first(),
            Repr::Large(m) => m.get_min(),
        }
    }

    /// The greatest entry.
    #[must_use]
    pub fn get_max(&self) -> Option<&(K, V)> {
        match &self.0 {
            Repr::Small(None) => None,
            Repr::Small(Some(v)) => v.last(),
            Repr::Large(m) => m.get_max(),
        }
    }

    /// From entries sorted by key with distinct keys.
    fn from_sorted(v: Vec<(K, V)>) -> Self {
        if v.is_empty() {
            PMap(Repr::Small(None))
        } else if v.len() <= SMALL_MAX {
            PMap(Repr::Small(Some(Rc::new(v))))
        } else {
            PMap(Repr::Large(v.into_iter().collect()))
        }
    }
}

/// Entries in key order, of a [`PMap`].
pub struct Iter<'a, K, V>(IterRepr<'a, K, V>);

enum IterRepr<'a, K, V> {
    Small(std::slice::Iter<'a, (K, V)>),
    Large(im::ordmap::Iter<'a, K, V>),
}

impl<'a, K: Ord, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);
    fn next(&mut self) -> Option<Self::Item> {
        match &mut self.0 {
            IterRepr::Small(it) => it.next().map(|(k, v)| (k, v)),
            IterRepr::Large(it) => it.next(),
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match &self.0 {
            IterRepr::Small(it) => it.size_hint(),
            IterRepr::Large(it) => it.size_hint(),
        }
    }
}

impl<K: Ord, V> DoubleEndedIterator for Iter<'_, K, V> {
    fn next_back(&mut self) -> Option<Self::Item> {
        match &mut self.0 {
            IterRepr::Small(it) => it.next_back().map(|(k, v)| (k, v)),
            IterRepr::Large(it) => it.next_back(),
        }
    }
}

impl<'a, K: Ord + Clone, V: Clone> IntoIterator for &'a PMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, K, V>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// The owned entries in key order, of a [`PMap`].
pub struct IntoIter<K, V>(IntoIterRepr<K, V>);

enum IntoIterRepr<K, V> {
    Small(std::vec::IntoIter<(K, V)>),
    Large(im::ordmap::ConsumingIter<(K, V)>),
}

impl<K: Ord + Clone, V: Clone> Iterator for IntoIter<K, V> {
    type Item = (K, V);
    fn next(&mut self) -> Option<(K, V)> {
        match &mut self.0 {
            IntoIterRepr::Small(it) => it.next(),
            IntoIterRepr::Large(it) => it.next(),
        }
    }
}

impl<K: Ord + Clone, V: Clone> IntoIterator for PMap<K, V> {
    type Item = (K, V);
    type IntoIter = IntoIter<K, V>;
    fn into_iter(self) -> Self::IntoIter {
        IntoIter(match self.0 {
            Repr::Small(None) => IntoIterRepr::Small(Vec::new().into_iter()),
            Repr::Small(Some(v)) => {
                IntoIterRepr::Small(Rc::try_unwrap(v).unwrap_or_else(|v| (*v).clone()).into_iter())
            }
            Repr::Large(m) => IntoIterRepr::Large(m.into_iter()),
        })
    }
}

impl<K: Ord + Clone, V: Clone> FromIterator<(K, V)> for PMap<K, V> {
    /// As `im::OrdMap`'s: inserted in order, so a later entry for a key wins.
    fn from_iter<I: IntoIterator<Item = (K, V)>>(it: I) -> Self {
        let mut v: Vec<(K, V)> = it.into_iter().collect();
        // Stable, so equal keys keep their order; then keep the last of each.
        v.sort_by(|a, b| a.0.cmp(&b.0));
        let mut out: Vec<(K, V)> = Vec::with_capacity(v.len());
        for e in v {
            match out.last_mut() {
                Some(last) if last.0 == e.0 => *last = e,
                _ => out.push(e),
            }
        }
        Self::from_sorted(out)
    }
}

impl<K: Ord + Clone, V: Clone> Extend<(K, V)> for PMap<K, V> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, it: I) {
        for (k, v) in it {
            self.insert(k, v);
        }
    }
}

impl<K: Ord + Clone, V: Clone + PartialEq> PartialEq for PMap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.ptr_eq(other) || (self.len() == other.len() && self.iter().eq(other.iter()))
    }
}

impl<K: Ord + Clone, V: Clone + Eq> Eq for PMap<K, V> {}

impl<K: Ord + Clone + Hash, V: Clone + Hash> Hash for PMap<K, V> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        for e in self.iter() {
            e.hash(state);
        }
    }
}

impl<K: Ord + Clone + fmt::Debug, V: Clone + fmt::Debug> fmt::Debug for PMap<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<'a, BK, K, V> std::ops::Index<&'a BK> for PMap<K, V>
where
    BK: Ord + ?Sized,
    K: Ord + Clone + Borrow<BK>,
    V: Clone,
{
    type Output = V;
    fn index(&self, k: &BK) -> &V {
        self.get(k).expect("PMap::index: no entry for the key")
    }
}

/* -------------------------------------------------------------------------- */
/* Sets                                                                       */
/* -------------------------------------------------------------------------- */

/// A persistent ordered set: a [`PMap`] to `()`.
pub struct PSet<A>(PMap<A, ()>);

impl<A> Clone for PSet<A> {
    fn clone(&self) -> Self {
        PSet(self.0.clone())
    }
}

impl<A> Default for PSet<A> {
    fn default() -> Self {
        PSet(PMap::default())
    }
}

impl<A: Ord + Clone> PSet<A> {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn unit(a: A) -> Self {
        PSet(PMap::unit(a, ()))
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[must_use]
    pub fn contains<BA>(&self, a: &BA) -> bool
    where
        BA: Ord + ?Sized,
        A: Borrow<BA>,
    {
        self.0.contains_key(a)
    }

    /// Insert, returning the element that was there; the new element
    /// replaces an equal one (as `im::OrdSet`).
    pub fn insert(&mut self, a: A) -> Option<A> {
        let old = self.0.get_key_value(&a).map(|(k, ())| k.clone());
        self.0.insert(a, ());
        old
    }

    pub fn remove<BA>(&mut self, a: &BA) -> Option<A>
    where
        BA: Ord + ?Sized,
        A: Borrow<BA>,
    {
        let k = self.0.get_key_value(a).map(|(k, ())| k.clone())?;
        self.0.remove(a);
        Some(k)
    }

    /// A copy with `a` in it.
    #[must_use]
    pub fn update(&self, a: A) -> Self {
        let mut out = self.clone();
        out.insert(a);
        out
    }

    /// A copy without `a`.
    #[must_use]
    pub fn without<BA>(&self, a: &BA) -> Self
    where
        BA: Ord + ?Sized,
        A: Borrow<BA>,
    {
        PSet(self.0.without(a))
    }

    /// `im::OrdSet::union`, step for step: the smaller set's elements are
    /// inserted into the larger, replacing equal ones.
    #[must_use]
    pub fn union(self, other: Self) -> Self {
        let (mut out, consumed) = if self.len() >= other.len() { (self, other) } else { (other, self) };
        for a in consumed {
            out.insert(a);
        }
        out
    }

    #[must_use]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        self.0.ptr_eq(&other.0)
    }

    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &A> + '_ {
        self.0.keys()
    }

    #[must_use]
    pub fn get_min(&self) -> Option<&A> {
        self.0.get_min().map(|(a, ())| a)
    }

    #[must_use]
    pub fn get_max(&self) -> Option<&A> {
        self.0.get_max().map(|(a, ())| a)
    }

    /// From an `im::OrdSet`, for callers that built one.
    #[must_use]
    pub fn from_ord_set(s: OrdSet<A>) -> Self {
        s.into_iter().collect()
    }
}

impl<A: Ord + Clone> FromIterator<A> for PSet<A> {
    /// As `im::OrdSet`'s: a later equal element replaces an earlier one.
    fn from_iter<I: IntoIterator<Item = A>>(it: I) -> Self {
        PSet(it.into_iter().map(|a| (a, ())).collect())
    }
}

impl<A: Ord + Clone> Extend<A> for PSet<A> {
    fn extend<I: IntoIterator<Item = A>>(&mut self, it: I) {
        for a in it {
            self.insert(a);
        }
    }
}

impl<A: Ord + Clone> IntoIterator for PSet<A> {
    type Item = A;
    type IntoIter = std::iter::Map<IntoIter<A, ()>, fn((A, ())) -> A>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter().map(|(a, ())| a)
    }
}

impl<'a, A: Ord + Clone> IntoIterator for &'a PSet<A> {
    type Item = &'a A;
    type IntoIter = std::iter::Map<Iter<'a, A, ()>, fn((&'a A, &'a ())) -> &'a A>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(|(a, ())| a)
    }
}

impl<A: Ord + Clone> PartialEq for PSet<A> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<A: Ord + Clone> Eq for PSet<A> {}

impl<A: Ord + Clone + Hash> Hash for PSet<A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl<A: Ord + Clone + fmt::Debug> fmt::Debug for PSet<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_and_large_agree_with_an_ord_map() {
        let mut p: PMap<u32, u32> = PMap::new();
        let mut o: OrdMap<u32, u32> = OrdMap::new();
        let snap = p.clone();
        for i in 0..200u32 {
            let k = (i * 37) % 101;
            assert_eq!(p.insert(k, i), o.insert(k, i));
            if i % 7 == 0 {
                assert_eq!(p.remove(&((i * 11) % 101)), o.remove(&((i * 11) % 101)));
            }
            assert_eq!(p.len(), o.len());
            assert!(p.iter().eq(o.iter()));
        }
        assert!(snap.is_empty(), "a clone is not changed by inserts into the original");
        let q: PMap<u32, u32> = o.iter().map(|(k, v)| (*k, *v)).collect();
        assert_eq!(p, q);
        let a: PMap<u32, u32> = [(1, 1), (2, 2)].into_iter().collect();
        let b: PMap<u32, u32> = [(2, 20), (3, 30)].into_iter().collect();
        let u = a.clone().union_with(b, |x, y| x + y);
        assert_eq!(u.iter().map(|(k, v)| (*k, *v)).collect::<Vec<_>>(), vec![(1, 1), (2, 22), (3, 30)]);
        let dup: PMap<u32, u32> = [(5, 1), (5, 2)].into_iter().collect();
        assert_eq!(dup.get(&5), Some(&2), "a later entry for a key wins, as in im");
        assert_eq!(format!("{a:?}"), format!("{:?}", [(1u32, 1u32), (2, 2)].into_iter().collect::<OrdMap<u32, u32>>()));
    }
}
