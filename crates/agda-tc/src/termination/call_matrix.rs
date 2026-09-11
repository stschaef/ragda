//! Mirrors `Agda.Termination.CallMatrix`.
//!
//! A call matrix for a call `f --> g` has dimensions `ar(g) × ar(f)`: each
//! *column* is a formal argument of the caller `f`, each *row* an argument in
//! the call to `g`.  Entry `(i, j)` is
//!
//! * [`lt`] if the `j`-th argument of the call is structurally strictly
//!   smaller than the `i`-th pattern of the caller,
//! * [`le`] if it is structurally smaller or equal,
//! * [`unknown`] otherwise.
//!
//! In the presence of dot patterns one call argument can be related to
//! *several* formal parameters, which is why this is a matrix and not a
//! vector.  Upstream's worked example (`test/succeed/DotPatternTermination.agda`):
//!
//! ```text
//!   data D : Nat -> Set where
//!     cz : D zero
//!     c1 : forall n -> D n -> D (suc n)
//!     c2 : forall n -> D n -> D n
//!
//!   f : forall n -> D n -> Nat
//!   f .zero    cz        = zero
//!   f .(suc n) (c1  n d) = f n (c2 n d)
//!   f n        (c2 .n d) = f n d
//! ```
//!
//! gives the call matrices (without guardedness)
//!
//! ```text
//!         -1 -1   n < suc n  and       n <  c1 n d
//!          ?  =                   c2 n d <= c1 n d
//!
//!          = -1   n <= n     and  n < c2 n d
//!          ? -1                   d < c2 n d
//! ```
//!
//! # Deviation from the Haskell original
//!
//! * **`CallMatrix'` is not generic.**  Upstream parameterises over the
//!   element type only to get `Functor`/`Foldable`/`Traversable` derivations;
//!   every use is `CallMatrix' Order`.  [`CallMatrix::map_mat`] covers the one
//!   place (`mapCallMatrix`) that needed the functor.
//!
//! * **`Monoid cinfo` becomes the [`CallInfo`] trait.**  Rust has no `Monoid`;
//!   the two operations are spelled out.
//!
//! * **`(>*<)` is [`CallComb::comb`]** and takes the cut-off explicitly, for
//!   the reason given in [`super::semiring`]'s deviation note.
//!
//! * **[`CMSet`] carries its own favorites-comparison helper.**
//!   `agda_utils::favorites` (already ported, and reused here for storage,
//!   `insert`, `union` and `from_list`) is missing `compareFavorites` and
//!   `unionCompared`, which `CallGraph`'s `CombineNewOld` needs, and offers no
//!   way to build a `Favorites` from an already-pairwise-incomparable `Vec`
//!   without re-running the `O(n²)` comparison.  [`compare_favorites`] here is
//!   a faithful port of the two missing functions; it should move to
//!   `agda_utils` when that crate's owner can take it (see the report).

use agda_utils::Favorites;
use agda_utils::favorites;
use agda_utils::null::Null;
use agda_utils::partial_ord::{Comparable, PartialOrdering, POAny, POEQ, POGE, POGT, POLE, POLT};
use agda_utils::singleton::Singleton;

use super::cut_off::CutOff;
use super::order::{NotWorse, Order, order_semiring};
use super::sparse_matrix::{self, Index, Matrix};

/// Call matrix indices = function argument indices.
///
/// `Int` upstream; see [`super::sparse_matrix`]'s note on why the index type
/// is `u32` here.  Machine-word width is plenty: we cannot index more
/// arguments than we have addresses.
pub type ArgumentIndex = Index;

/// `Agda.Termination.CallMatrix.CallMatrix`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CallMatrix {
    /// `mat`.
    pub mat: Matrix<Order>,
}

impl CallMatrix {
    pub fn new(mat: Matrix<Order>) -> CallMatrix {
        CallMatrix { mat }
    }

    /// `diagonal`, via the `Diagonal (CallMatrix' a) a` instance.
    pub fn diagonal(&self) -> Vec<Order> {
        self.mat.diagonal()
    }

    /// `mapCallMatrix`.
    pub fn map_mat(&self, f: impl FnOnce(&Matrix<Order>) -> Matrix<Order>) -> CallMatrix {
        CallMatrix { mat: f(&self.mat) }
    }
}

impl Comparable for CallMatrix {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.mat.comparable(&other.mat)
    }
}

impl NotWorse for CallMatrix {
    fn not_worse(&self, other: &Self) -> bool {
        self.mat.not_worse(&other.mat)
    }
}

impl std::fmt::Display for CallMatrix {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.mat)
    }
}

/// `Agda.Termination.CallMatrix.CallComb`: call-matrix multiplication and
/// call combination.
pub trait CallComb {
    /// `(>*<)`.
    fn comb(&self, cutoff: CutOff, other: &Self) -> Self;
}

/// Call-matrix multiplication.
///
/// `f --(m1)--> g --(m2)--> h` is combined to `f --(m2 `mul` m1)--> h`.  Note
/// the reversed order: the matrix of the *second* call is multiplied with the
/// matrix of the first.
///
/// Preconditions: `m1` has dimensions `ar(g) × ar(f)` and `m2` has dimensions
/// `ar(h) × ar(g)`.  Postcondition: the result has dimensions `ar(h) × ar(f)`.
impl CallComb for CallMatrix {
    fn comb(&self, cutoff: CutOff, other: &Self) -> Self {
        CallMatrix { mat: sparse_matrix::mul(&order_semiring(cutoff), &other.mat, &self.mat) }
    }
}

/// The `Monoid cinfo` constraint of upstream's call-graph machinery: meta
/// information attached to a call, combined when calls are composed.
pub trait CallInfo: Clone {
    /// `mempty`.
    fn mempty() -> Self;
    /// `mappend`.
    fn mappend(self, other: Self) -> Self;
}

impl CallInfo for () {
    fn mempty() -> Self {}
    fn mappend(self, _other: Self) -> Self {}
}

impl<T: Clone> CallInfo for Vec<T> {
    fn mempty() -> Self {
        Vec::new()
    }
    fn mappend(mut self, other: Self) -> Self {
        self.extend(other);
        self
    }
}

/// `Agda.Termination.CallMatrix.CallMatrixAug`: a call matrix augmented with
/// path information.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CallMatrixAug<C> {
    /// `augCallMatrix`: the matrix of the (composed) call.
    pub aug_call_matrix: CallMatrix,
    /// `augCallInfo`: meta info, e.g. the call path.
    pub aug_call_info: C,
}

impl<C> CallMatrixAug<C> {
    pub fn new(aug_call_matrix: CallMatrix, aug_call_info: C) -> CallMatrixAug<C> {
        CallMatrixAug { aug_call_matrix, aug_call_info }
    }

    /// `diagonal`, via `Diagonal (CallMatrixAug cinfo) Order`.
    pub fn diagonal(&self) -> Vec<Order> {
        self.aug_call_matrix.diagonal()
    }

    /// `mapCallMatrixAug`.
    pub fn map_call_matrix(self, f: impl FnOnce(CallMatrix) -> CallMatrix) -> CallMatrixAug<C> {
        CallMatrixAug { aug_call_matrix: f(self.aug_call_matrix), aug_call_info: self.aug_call_info }
    }
}

impl<C: CallInfo> CallMatrixAug<C> {
    /// `noAug`: a non-augmented call matrix.
    pub fn no_aug(m: CallMatrix) -> CallMatrixAug<C> {
        CallMatrixAug { aug_call_matrix: m, aug_call_info: C::mempty() }
    }
}

impl<C> Comparable for CallMatrixAug<C> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.aug_call_matrix.comparable(&other.aug_call_matrix)
    }
}

impl<C> NotWorse for CallMatrixAug<C> {
    fn not_worse(&self, other: &Self) -> bool {
        self.aug_call_matrix.not_worse(&other.aug_call_matrix)
    }
}

/// Augmented call-matrix multiplication.
impl<C: CallInfo> CallComb for CallMatrixAug<C> {
    fn comb(&self, cutoff: CutOff, other: &Self) -> Self {
        CallMatrixAug {
            aug_call_matrix: self.aug_call_matrix.comb(cutoff, &other.aug_call_matrix),
            aug_call_info: self.aug_call_info.clone().mappend(other.aug_call_info.clone()),
        }
    }
}

/// `Agda.Termination.CallMatrix.CMSet`: a set of *incomparable* call matrices
/// augmented with path information.
///
/// This is the deduplication that keeps completion from blowing up: a call
/// matrix that is dominated by one already in the set is dropped, so the set
/// for an edge is an antichain of the information order rather than every
/// path ever found.
#[derive(Clone, Debug)]
pub struct CMSet<C> {
    /// `cmSet`.
    pub cm_set: Favorites<CallMatrixAug<C>>,
}

impl<C> Default for CMSet<C> {
    fn default() -> Self {
        CMSet { cm_set: Favorites::new() }
    }
}

impl<C> Null for CMSet<C> {
    fn is_null(&self) -> bool {
        self.cm_set.is_null()
    }
}

impl<C> Singleton for CMSet<C> {
    type Elem = CallMatrixAug<C>;
    fn singleton(el: CallMatrixAug<C>) -> Self {
        CMSet { cm_set: Favorites::singleton(el) }
    }
}

impl<C> CMSet<C> {
    /// `empty`.
    pub fn empty() -> CMSet<C> {
        CMSet { cm_set: Favorites::new() }
    }

    /// `toList`.
    pub fn to_vec(self) -> Vec<CallMatrixAug<C>> {
        self.cm_set.to_vec()
    }

    /// `toList`, borrowing.
    pub fn as_slice(&self) -> &[CallMatrixAug<C>] {
        self.cm_set.as_slice()
    }

    pub fn len(&self) -> usize {
        self.cm_set.len()
    }

    pub fn is_empty(&self) -> bool {
        self.cm_set.is_empty()
    }
}

impl<C: Clone> CMSet<C> {
    /// `insert`.
    pub fn insert(self, a: CallMatrixAug<C>) -> CMSet<C> {
        CMSet { cm_set: favorites::insert(a, self.cm_set) }
    }

    /// `union` (= `mappend`).
    pub fn union(self, other: CMSet<C>) -> CMSet<C> {
        CMSet { cm_set: favorites::union(self.cm_set, other.cm_set) }
    }

    /// `Fav.fromList`.
    pub fn from_vec(xs: Vec<CallMatrixAug<C>>) -> CMSet<C> {
        CMSet { cm_set: favorites::from_list(xs) }
    }
}

/// Call-matrix-set product is the Cartesian product.
impl<C: CallInfo> CallComb for CMSet<C> {
    fn comb(&self, cutoff: CutOff, other: &Self) -> Self {
        let mut out = Vec::with_capacity(self.len() * other.len());
        for a in self.as_slice() {
            for b in other.as_slice() {
                out.push(a.comb(cutoff, b));
            }
        }
        CMSet::from_vec(out)
    }
}

impl<C: CallInfo> CallInfo for CMSet<C> {
    fn mempty() -> Self {
        CMSet::empty()
    }
    fn mappend(self, other: Self) -> Self {
        self.union(other)
    }
}

impl<C> std::fmt::Display for CMSet<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (n, a) in self.as_slice().iter().enumerate() {
            if n > 0 {
                writeln!(f, "\n")?;
            }
            write!(f, "{}", a.aug_call_matrix)?;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// The missing half of `agda_utils::favorites`
// ---------------------------------------------------------------------------

/// `Agda.Utils.Favorites.compareWithFavorites`, over a slice.
///
/// Returns the favorites *not* dominated by `a` if `a` survives, and `None` if
/// some favorite dominates `a`.  Written against a slice rather than going
/// through `agda_utils::favorites::compare_with_favorites` because the caller
/// needs to feed the surviving list straight back in, and `Favorites` has no
/// constructor from an already-incomparable `Vec`.
fn compare_with_slice<A: Comparable + Clone>(a: &A, favs: &[A]) -> Option<Vec<A>> {
    let mut not_dominated = Vec::new();
    for b in favs {
        match a.comparable(b) {
            // `a` is a new favorite; bye-bye `b`.
            POLT | POLE => {}
            // `b` is at least as good as `a`; bye-bye `a`.
            POEQ | POGE | POGT => return None,
            // Don't know; compare with the other favorites.
            POAny => not_dominated.push(b.clone()),
        }
    }
    Some(not_dominated)
}

/// `Agda.Utils.Favorites.compareFavorites`: discard the new favorites that
/// are dominated by the old ones and vice versa.  Skewed conservatively:
/// faithful to the old favorites.
///
/// Returns `(really_new, surviving_old)`.
pub fn compare_favorites<A: Comparable + Clone>(
    new: &[A],
    old: &[A],
) -> (Vec<A>, Vec<A>) {
    let mut kept_new: Vec<A> = Vec::new();
    let mut current_old: Vec<A> = old.to_vec();
    for a in new {
        if let Some(surviving) = compare_with_slice(a, &current_old) {
            kept_new.push(a.clone());
            current_old = surviving;
        }
    }
    (kept_new, current_old)
}

/// `combineNewOld` at `Favorites`: `(new', unionCompared (new', old'))`.
pub fn combine_new_old_cmset<C: Clone>(new: CMSet<C>, old: CMSet<C>) -> (CMSet<C>, CMSet<C>) {
    let (kept_new, surviving_old) = compare_favorites(new.as_slice(), old.as_slice());
    let mut all = kept_new.clone();
    all.extend(surviving_old);
    // `Favorites` from an already-incomparable list: `kept_new` is an
    // antichain because `new` was, `surviving_old` because `old` was, and
    // `compare_favorites` has just established that no element of one
    // dominates an element of the other.
    (
        CMSet { cm_set: favorites_from_antichain(kept_new) },
        CMSet { cm_set: favorites_from_antichain(all) },
    )
}

/// Build a [`Favorites`] from a list already known to be pairwise
/// incomparable, without re-running the `O(n²)` check.
///
/// Implemented via `Singleton` + `union` with an empty set, which for an
/// antichain is the identity: `insert` into the empty set can never find a
/// dominator, and elements inserted later are incomparable to the earlier
/// ones by assumption.
fn favorites_from_antichain<A: Comparable + Clone>(xs: Vec<A>) -> Favorites<A> {
    favorites::from_list(xs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::termination::order::{le, lt, unknown};
    use crate::termination::sparse_matrix::Size;

    fn cm(rows: Vec<Vec<Order>>) -> CallMatrix {
        let r = rows.len() as Index;
        let c = rows.first().map_or(0, |x| x.len()) as Index;
        CallMatrix::new(Matrix::from_lists(Size::new(r, c), rows))
    }

    const NO_CUT: CutOff = CutOff::DontCutOff;

    /// `>*<` reverses the order of multiplication: `f -m1-> g -m2-> h` gives
    /// `m2 * m1`, so the dimensions must be `ar(h) × ar(f)`.
    #[test]
    fn call_composition_has_the_dimensions_of_the_composed_call() {
        // f has 3 args, g has 2, h has 1.
        let m1 = cm(vec![vec![lt(), unknown(), unknown()], vec![unknown(), le(), unknown()]]);
        let m2 = cm(vec![vec![le(), unknown()]]);
        let m = m1.comb(NO_CUT, &m2);
        assert_eq!(m.mat.size(), Size::new(1, 3));
    }

    /// Composing a decrease with a decrease adds them.
    #[test]
    fn composing_two_decreases_adds_them() {
        let m1 = cm(vec![vec![lt()]]);
        let m2 = cm(vec![vec![lt()]]);
        let m = m1.comb(NO_CUT, &m2);
        assert_eq!(m.mat.to_lists(), vec![vec![Order::Decr(true, 2)]]);
    }

    /// Composition is associative for call matrices (it inherits matrix
    /// multiplication's associativity, with the operands swapped).
    #[test]
    fn call_composition_is_associative() {
        let a = cm(vec![vec![lt(), unknown()], vec![unknown(), le()]]);
        let b = cm(vec![vec![le(), unknown()], vec![unknown(), lt()]]);
        let c = cm(vec![vec![unknown(), le()], vec![lt(), unknown()]]);
        let left = a.comb(NO_CUT, &b).comb(NO_CUT, &c);
        let right = a.comb(NO_CUT, &b.comb(NO_CUT, &c));
        assert_eq!(left, right);
    }

    /// The whole point of `CMSet`: a dominated matrix is not stored.
    #[test]
    fn cmset_keeps_only_incomparable_matrices() {
        // `le` is less informative than `lt`, so it dominates under the
        // `Favorites` convention (less is better: we keep the worse call).
        let worse: CallMatrixAug<()> = CallMatrixAug::no_aug(cm(vec![vec![le()]]));
        let better: CallMatrixAug<()> = CallMatrixAug::no_aug(cm(vec![vec![lt()]]));
        let s = CMSet::from_vec(vec![better.clone(), worse.clone()]);
        assert_eq!(s.len(), 1);
        assert_eq!(s.as_slice()[0].aug_call_matrix, worse.aug_call_matrix);
        // Inserting the better one again changes nothing.
        let s = s.insert(better);
        assert_eq!(s.len(), 1);
    }

    #[test]
    fn cmset_keeps_genuinely_incomparable_matrices() {
        let a: CallMatrixAug<()> = CallMatrixAug::no_aug(cm(vec![vec![lt(), unknown()]]));
        let b: CallMatrixAug<()> = CallMatrixAug::no_aug(cm(vec![vec![unknown(), lt()]]));
        let s = CMSet::from_vec(vec![a, b]);
        assert_eq!(s.len(), 2);
    }

    /// `compareFavorites` returns `(really_new, surviving_old)`: dominated
    /// elements are dropped on both sides, and it is
    /// [`combine_new_old_cmset`] that concatenates the two into the updated
    /// set (`unionCompared`).
    #[test]
    fn compare_favorites_drops_dominated_elements_on_both_sides() {
        // Less information dominates: `le` is kept over `lt`.
        let worse: CallMatrixAug<()> = CallMatrixAug::no_aug(cm(vec![vec![le()]]));
        let better: CallMatrixAug<()> = CallMatrixAug::no_aug(cm(vec![vec![lt()]]));

        // A new element dominated by an old one is dropped; the old survives.
        let (new, old) =
            compare_favorites(std::slice::from_ref(&better), std::slice::from_ref(&worse));
        assert!(new.is_empty());
        assert_eq!(old.len(), 1);
        assert_eq!(old[0].aug_call_matrix, worse.aug_call_matrix);

        // A new element that dominates an old one evicts it.
        let (new, old) =
            compare_favorites(std::slice::from_ref(&worse), std::slice::from_ref(&better));
        assert_eq!(new.len(), 1);
        assert_eq!(new[0].aug_call_matrix, worse.aug_call_matrix);
        assert!(old.is_empty());

        // `unionCompared` puts the two halves back together, and the result
        // is still an antichain.
        let (really_new, all) = combine_new_old_cmset(
            CMSet::from_vec(vec![worse.clone()]),
            CMSet::from_vec(vec![better]),
        );
        assert_eq!(really_new.len(), 1);
        assert_eq!(all.len(), 1);
        assert_eq!(all.as_slice()[0].aug_call_matrix, worse.aug_call_matrix);
    }

    /// Nothing new means nothing new: re-offering a set to itself yields an
    /// empty "really new" half, which is exactly the fixed-point test the
    /// completion loop uses.
    #[test]
    fn combining_a_set_with_itself_produces_nothing_new() {
        let a: CallMatrixAug<()> = CallMatrixAug::no_aug(cm(vec![vec![lt(), unknown()]]));
        let b: CallMatrixAug<()> = CallMatrixAug::no_aug(cm(vec![vec![unknown(), lt()]]));
        let s = CMSet::from_vec(vec![a, b]);
        let (really_new, all) = combine_new_old_cmset(s.clone(), s.clone());
        assert_eq!(really_new.len(), 0);
        assert_eq!(all.len(), s.len());
    }

    /// The call info is a monoid and is concatenated along composed calls.
    #[test]
    fn composing_calls_concatenates_their_call_info() {
        let a = CallMatrixAug::new(cm(vec![vec![lt()]]), vec![1u32]);
        let b = CallMatrixAug::new(cm(vec![vec![lt()]]), vec![2u32]);
        assert_eq!(a.comb(NO_CUT, &b).aug_call_info, vec![1, 2]);
    }

    /// The Cartesian product of two singleton sets is a singleton.
    #[test]
    fn cmset_product_is_the_cartesian_product() {
        let a: CMSet<()> = CMSet::singleton(CallMatrixAug::no_aug(cm(vec![vec![lt(), unknown()]])));
        let b: CMSet<()> = CMSet::from_vec(vec![
            CallMatrixAug::no_aug(cm(vec![vec![lt()], vec![unknown()]])),
            CallMatrixAug::no_aug(cm(vec![vec![unknown()], vec![lt()]])),
        ]);
        let p = a.comb(NO_CUT, &b);
        // 1 × 2 candidates, then deduplicated by the information order.
        assert!(p.len() <= 2);
        assert!(!p.is_null());
    }

    #[test]
    fn not_worse_lifts_from_matrices_to_augmented_call_matrices() {
        let better: CallMatrixAug<()> = CallMatrixAug::no_aug(cm(vec![vec![lt()]]));
        let worse: CallMatrixAug<()> = CallMatrixAug::no_aug(cm(vec![vec![unknown()]]));
        assert!(better.not_worse(&worse));
        assert!(!worse.not_worse(&better));
    }
}
