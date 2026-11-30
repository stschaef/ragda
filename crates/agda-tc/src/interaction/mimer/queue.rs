//! `Data.PQueue.Min.MinQueue`, from `pqueue-1.7.0.0`, transcribed.
//!
//! Mimer keeps its search branches in a `MinQueue SearchBranch` whose `Ord`
//! compares the cost *only* (`Mimer/Types.hs`, `instance Ord SearchBranch`),
//! so branches of equal cost are told apart by nothing but the heap's shape.
//! Which of them is expanded first decides which solution is printed first,
//! so the shape is ported, not just the priority-queue interface: `insert`
//! (`Data/PQueue/Internals.hs:162`), `minView` (`:151`) and the binomial
//! forest underneath (`BinomialQueue/Internals.hs`: `incr`, `joinBin`,
//! `insertMin`, `extractBin`), with every `<=` where upstream has one.
//!
//! # Deviation from the Haskell original
//!
//! The rank-indexed nested types (`BinomForest rk`, `Succ rk`) become a
//! vector indexed by rank, and a tree's `Succ` chain becomes its child
//! vector, highest rank first.  The recursions over ranks become loops; a
//! rank is at most `log2` of the queue's size.

/// `BinomTree rk a`: a key, and the children of ranks `rk-1, …, 0` (the
/// `Succ` chain, outermost first).
#[derive(Debug)]
struct Tree<T> {
    key: i64,
    val: T,
    kids: Vec<Tree<T>>,
}

impl<T> Tree<T> {
    fn tip(key: i64, val: T) -> Tree<T> {
        Tree { key, val, kids: Vec::new() }
    }
}

/// `joinBin t1 t2`: `x1 <= x2` keeps `t1` on top, so ties favour the first.
fn join_bin<T>(mut t1: Tree<T>, mut t2: Tree<T>) -> Tree<T> {
    if t1.key <= t2.key {
        t1.kids.insert(0, t2);
        t1
    } else {
        t2.kids.insert(0, t1);
        t2
    }
}

/// `BinomQueue.MinQueue`: a forest, `forest[r]` the tree of rank `r` if any
/// (`Cons`), `None` for `Skip`.
#[derive(Debug)]
struct Forest<T> {
    trees: Vec<Option<Tree<T>>>,
}

impl<T> Forest<T> {
    fn new() -> Forest<T> {
        Forest { trees: Vec::new() }
    }

    /// `incr t f` from rank `r`: carry `t` up until a free slot.
    fn incr(&mut self, mut t: Tree<T>, mut r: usize) {
        loop {
            if self.trees.len() <= r {
                self.trees.resize_with(r + 1, || None);
            }
            match self.trees[r].take() {
                None => {
                    self.trees[r] = Some(t);
                    return;
                }
                Some(t2) => {
                    // `Cons t' f' -> Skip (incr (t `joinBin` t') f')`.
                    t = join_bin(t, t2);
                    r += 1;
                }
            }
        }
    }

    /// `insert x`.
    fn insert(&mut self, key: i64, val: T) {
        self.incr(Tree::tip(key, val), 0);
    }

    /// `insertMinQ x`: `x` is no greater than anything here, so it goes on top
    /// of every tree it meets, without a comparison.
    fn insert_min(&mut self, key: i64, val: T) {
        let mut t = Tree::tip(key, val);
        let mut r = 0usize;
        loop {
            if self.trees.len() <= r {
                self.trees.resize_with(r + 1, || None);
            }
            match self.trees[r].take() {
                None => {
                    self.trees[r] = Some(t);
                    return;
                }
                Some(t2) => {
                    // `insertMin (BinomTree x ts) (Cons t' f) = Skip
                    // (insertMin (BinomTree x (Succ t' ts)) f)`.
                    t.kids.insert(0, t2);
                    r += 1;
                }
            }
        }
    }

    /// `extractBin`: the first (lowest-rank) tree whose key is minimal comes
    /// out; its children are merged back into the ranks below it.
    fn extract_min(&mut self) -> Option<(i64, T)> {
        // `start` / `go min_above`: a later tree replaces the candidate only if
        // it is strictly smaller (`min_above <= x` keeps the earlier one).
        let mut best: Option<(usize, i64)> = None;
        for (r, t) in self.trees.iter().enumerate() {
            if let Some(t) = t {
                match best {
                    Some((_, k)) if k <= t.key => {}
                    _ => best = Some((r, t.key)),
                }
            }
        }
        let (k, _) = best?;
        let Some(tree) = self.trees[k].take() else { return None };
        // `Extract x ts (skip f)` at rank `k`, unwound down to rank 0: at each
        // rank `j < k` the child of rank `j` either fills an empty slot
        // (`incrExtract`) or is joined with the tree there and carried into
        // the ranks above (`incrExtract'`: `Skip $! incr' (t `joinBin`
        // kChild) ts`).
        let Tree { key, val, kids } = tree;
        debug_assert_eq!(kids.len(), k);
        for (i, child) in kids.into_iter().enumerate() {
            let j = k - 1 - i;
            match self.trees[j].take() {
                None => self.trees[j] = Some(child),
                Some(t) => {
                    let joined = join_bin(t, child);
                    self.incr(joined, j + 1);
                }
            }
        }
        while matches!(self.trees.last(), Some(None)) {
            self.trees.pop();
        }
        Some((key, val))
    }

    fn is_empty(&self) -> bool {
        self.trees.iter().all(Option::is_none)
    }
}

/// `Data.PQueue.Min.MinQueue`: the minimum held apart, the rest a forest.
#[derive(Debug)]
pub struct MinQueue<T> {
    min: Option<(i64, T)>,
    rest: Forest<T>,
    len: usize,
}

impl<T> MinQueue<T> {
    /// `singleton x`.
    pub fn singleton(key: i64, val: T) -> MinQueue<T> {
        MinQueue { min: Some((key, val)), rest: Forest::new(), len: 1 }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// `insert x q`.
    pub fn insert(&mut self, key: i64, val: T) {
        self.len += 1;
        match self.min.take() {
            None => self.min = Some((key, val)),
            Some((k0, v0)) => {
                if key <= k0 {
                    // `x <= x' = MinQueue (n + 1) x (BQ.insertMinQ x' ts)`.
                    self.rest.insert_min(k0, v0);
                    self.min = Some((key, val));
                } else {
                    self.min = Some((k0, v0));
                    self.rest.insert(key, val);
                }
            }
        }
    }

    /// `minView q`.
    pub fn min_view(&mut self) -> Option<(i64, T)> {
        let out = self.min.take()?;
        self.len -= 1;
        if !self.rest.is_empty() {
            self.min = self.rest.extract_min();
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::MinQueue;

    fn drain(mut q: MinQueue<u32>) -> Vec<(i64, u32)> {
        let mut out = Vec::new();
        while let Some(x) = q.min_view() {
            out.push(x);
        }
        out
    }

    #[test]
    fn ascending_by_key() {
        let mut q = MinQueue::singleton(5, 0);
        for (i, k) in [3, 9, 1, 7, 2, 8].into_iter().enumerate() {
            q.insert(k, i as u32 + 1);
        }
        let keys: Vec<i64> = drain(q).into_iter().map(|x| x.0).collect();
        assert_eq!(keys, vec![1, 2, 3, 5, 7, 8, 9]);
    }

    /// Ties come out in the order the binomial heap's shape dictates, which
    /// is not insertion order.  Traced by hand from `pqueue-1.7.0.0`:
    /// `singleton a; insert b; insert c; insert d` (all equal) gives
    /// `min = d` (`x <= x'` puts the newcomer on top), and the forest is
    /// `insertMinQ` of `a`, then of `b`, then of `c`.
    #[test]
    fn ties_follow_the_heap_shape() {
        let mut q = MinQueue::singleton(0, 0);
        q.insert(0, 1);
        q.insert(0, 2);
        q.insert(0, 3);
        let order: Vec<u32> = drain(q).into_iter().map(|x| x.1).collect();
        // min 3; forest after insertMinQ 0, 1, 2: rank0 = 2, rank1 = 1[0].
        // extract: rank0 (2) wins the tie; then rank1's 1, then 0.
        assert_eq!(order, vec![3, 2, 1, 0]);
    }
}
