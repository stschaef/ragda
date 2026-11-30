//! A process-wide, append-only interning table with lock-free reads.
//!
//! The pattern of [`crate::interner`] for values other than strings: every
//! value is leaked once and never reclaimed, a [`Mutex`] serialises appends,
//! and reads go through pages of write-once slots, so a reader takes no lock
//! and writes no shared cache line.
//!
//! What it is for: the small side tables of the type checker's term arena
//! (`ArgInfo`, `NamedName`, `PatternInfo`, ...), whose handles a node stores.
//! With one table per process, a handle means the same value in every `-j`
//! worker's state, which is what lets decoded nodes be shared between them
//! (upstream's workers share decoded interfaces, `workerModules`,
//! `Interaction/Imports.hs`).  The id a value gets depends on which thread
//! interned it first, so nothing may read meaning into the number: equal ids
//! are equal values (under the table's equality), and that is all.
//!
//! The table holds one representative per equivalence class of the equality
//! the caller hashes and compares by.  Where that equality ignores a payload
//! (a range), the representative's payload is whichever thread got there
//! first: a caller that must see its *own* payload keeps a local copy, as
//! `Terms` does.

use smallvec::SmallVec;
use std::sync::{Mutex, OnceLock};

/// `log2` of the slots per page.
const PAGE_BITS: u32 = 10;
const PAGE: usize = 1 << PAGE_BITS;
/// Pages per table: room for 4M entries.  Interning past that panics.
const PAGES: usize = 1 << 12;

struct Inner<T: 'static> {
    /// Ids by caller-supplied hash; an `Eq` scan resolves collisions.
    buckets: rustc_hash::FxHashMap<u64, SmallVec<[u32; 1]>>,
    len: u32,
    _t: std::marker::PhantomData<&'static T>,
}

/// See the module documentation.
pub struct GlobalTable<T: 'static> {
    pages: Box<[OnceLock<Box<[OnceLock<&'static T>]>>]>,
    inner: Mutex<Inner<T>>,
}

impl<T: Eq + Send + Sync + 'static> GlobalTable<T> {
    /// An empty table.
    pub fn new() -> Self {
        GlobalTable {
            pages: (0..PAGES).map(|_| OnceLock::new()).collect(),
            inner: Mutex::new(Inner { buckets: rustc_hash::FxHashMap::default(), len: 0, _t: std::marker::PhantomData }),
        }
    }

    /// The id of the class of `v`, entering `v` as its representative if
    /// the class is new.  `hash` must agree with `T`'s `Eq`: equal values,
    /// equal hashes.  A constant is allowed and makes the table a scan.
    pub fn intern(&self, v: &T, hash: u64) -> u32
    where
        T: Clone,
    {
        let mut g = self.inner.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(b) = g.buckets.get(&hash) {
            for &id in b {
                if self.get(id).is_some_and(|x| x == v) {
                    return id;
                }
            }
        }
        let id = g.len;
        let page = self.pages.get((id >> PAGE_BITS) as usize).expect("global table exhausted");
        let page = page.get_or_init(|| (0..PAGE).map(|_| OnceLock::new()).collect());
        let leaked: &'static T = Box::leak(Box::new(v.clone()));
        // Published before the id is handed out, so whoever holds the id
        // finds the value.
        let _ = page[id as usize & (PAGE - 1)].set(leaked);
        g.len = id + 1;
        g.buckets.entry(hash).or_default().push(id);
        id
    }

    /// The id of the class of `v` if it has one, without entering it.
    pub fn lookup(&self, v: &T, hash: u64) -> Option<u32> {
        let g = self.inner.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        g.buckets.get(&hash)?.iter().copied().find(|&id| self.get(id).is_some_and(|x| x == v))
    }

    /// The representative behind an id, or `None` for one this table did
    /// not hand out.
    #[inline]
    pub fn get(&self, id: u32) -> Option<&'static T> {
        self.pages.get((id >> PAGE_BITS) as usize)?.get()?.get(id as usize & (PAGE - 1))?.get().copied()
    }

    /// How many ids have been handed out.
    pub fn len(&self) -> u32 {
        self.inner.lock().unwrap_or_else(std::sync::PoisonError::into_inner).len
    }

    /// No id handed out yet?
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl<T: Eq + Send + Sync + 'static> Default for GlobalTable<T> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_values_share_an_id_across_threads() {
        let t: &'static GlobalTable<String> = Box::leak(Box::new(GlobalTable::new()));
        let a = t.intern(&"a".to_owned(), 1);
        let ids: Vec<u32> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..4).map(|_| s.spawn(|| t.intern(&"a".to_owned(), 1))).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert!(ids.iter().all(|&i| i == a));
        let b = t.intern(&"b".to_owned(), 1);
        assert_ne!(a, b);
        assert_eq!(t.get(b).map(String::as_str), Some("b"));
        assert_eq!(t.get(99), None);
        assert_eq!(t.len(), 2);
    }

    #[test]
    fn pages_past_the_first_are_readable() {
        let t: GlobalTable<u32> = GlobalTable::new();
        for k in 0..(PAGE as u32 + 5) {
            assert_eq!(t.intern(&k, u64::from(k)), k);
        }
        assert_eq!(t.get(PAGE as u32 + 3), Some(&(PAGE as u32 + 3)));
    }
}
